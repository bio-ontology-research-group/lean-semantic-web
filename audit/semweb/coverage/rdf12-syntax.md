# RDF 1.2 concrete syntaxes (N-Triples, N-Quads, Turtle, TriG, XML Syntax, Schema): Lean translation coverage

## Documents

All six are W3C Working Drafts (not Recommendations); all fetched 11 December 2026. Saved
copies (HTML and a text dump of each) are in the scratch directory
`<scratch>/full/rdf12-syntax/src/`.

| Document | Version | URL | Saved file |
|---|---|---|---|
| RDF 1.2 N-Triples (main document) | W3C Working Draft 22 November 2026 | https://www.w3.org/TR/2026/WD-rdf12-n-triples-20261122/ (https://www.w3.org/TR/rdf12-n-triples/) | src/rdf12-n-triples.html |
| RDF 1.2 N-Quads | W3C Working Draft 20 November 2026 | https://www.w3.org/TR/2026/WD-rdf12-n-quads-20261120/ | src/rdf12-n-quads.html |
| RDF 1.2 Turtle | W3C Working Draft 11 November 2026 | https://www.w3.org/TR/2026/WD-rdf12-turtle-20261111/ | src/rdf12-turtle.html |
| RDF 1.2 TriG | W3C Working Draft 26 November 2026 | https://www.w3.org/TR/2026/WD-rdf12-trig-20261126/ | src/rdf12-trig.html |
| RDF 1.2 XML Syntax (secondary) | W3C Working Draft 10 December 2026 | https://www.w3.org/TR/2026/WD-rdf12-xml-20261210/ | src/rdf12-xml.html; linked example inputs/outputs example07-24 .rdf/.nt in src/xml-examples/ |
| RDF 1.2 Schema (secondary) | W3C Working Draft 23 November 2026 | https://www.w3.org/TR/2026/WD-rdf12-schema-20261123/ | src/rdf12-schema.html |
| For comparison: RDF 1.1 N-Triples, N-Quads, Turtle, TriG (Recommendations, 25 February 2014) | | https://www.w3.org/TR/n-triples/ etc. | `full/turtle-family/src/*.txt` (saved by the RDF 1.1 audit) |
| For comparison: RDF 1.2 Semantics, axiomatic triples | W3C Working Draft (fetched 11 December 2026) | https://www.w3.org/TR/rdf12-semantics/ | `full/rdf12/src/semantics-2026-12-11.txt` (saved by the RDF 1.2 audit) |
| Delegated: RFC 5646 (BCP 47) section 2.1 ABNF | RFC, September 2009 | https://www.rfc-editor.org/rfc/rfc5646 | src/rfc5646.txt |
| Test suite: W3C rdf-tests, `rdf/rdf12/` (N-Triples, N-Quads, Turtle, TriG, XML) | GitHub main branch, fetched 11 December 2026 | https://github.com/w3c/rdf-tests | tests/rdf/rdf12/ (539 files, read as data) |

Lean files (all under `Owl2Verify/SemWeb/Full/`): `Rdf12Syntax.lean` (imports the parts) and
`Rdf12Syntax/{Base, NTriples, TurtleSyntax, TurtleEval, TurtleLiteral, Examples, Diff, Xml,
XmlChecks, XmlEmbedded, MediaType, Schema, SuiteNTriples, SuiteTurtle}.lean`. No other `Full/` module is imported. Copied
definitions (with attribution in the docstrings): the regular-expression engine `Re` with its
matcher, `cps!`, the naive `simpleResolve`/`hasScheme` test parameters and the idea of the
backtracking isomorphism check, from `Full/TurtleFamily/Base.lean`.

## Summary

- 243 items in the coverage table: 210 full, 6 simplified, 18 parameter, 3 omitted, 6 informative.
- About 4,690 lines of Lean in 15 files (largest 637 lines); 123 theorems, 0 `example`s.
  Checked document examples: N-Triples 6 of 7, N-Quads 5 of 6, Turtle 41 of 45, TriG 3 of 3,
  RDF/XML 7 linked examples in the repository and all 18 linked examples in the scratch run;
  74 test-suite cases transcribed in the repository; the whole RDF 1.2 text-syntax test suites
  (320 cases) and RDF/XML suite (31 cases) run outside it.
- Every compiled theorem depends only on `propext`, `Classical.choice`, `Quot.sound` (or on
  none); no `sorry`, `axiom`, `native_decide`, `partial`, `unsafe`.
- Three most important limits:
  1. IRI resolution (RFC 3986), the generic-IRI syntax check, the version labels of later
     specifications, XML parsing and the
     XPath serialisation of XML literals are parameters; checks use a naive resolver that is
     right only for the reference forms in the examples and tests.
  2. Turtle 7.3 is translated twice: `TurtleEval` follows the documented expansions and the test
     suite (all 32 evaluation tests pass), while the word-for-word reading `TurtleLiteral`
     (one global parser state) disagrees with the examples and 12 of 32 tests (Observation 7).
     The documents' own term constructors are therefore "simplified" in the table.
  3. RDF/XML 1.2 needed six reading choices where its productions disagree with each other, the
     summary, the examples or the tests (Observations 12, 14-17); one test (`rdf12-xml-tt-01`)
     disagrees with the text whichever reading is taken, and fails. RDF Schema is translated as
     vocabulary statements only; its meaning is in RDF 1.2 Semantics.

## Diff list (RDF 1.1 to RDF 1.2)

Made first, from the 1.1 Recommendations and the 1.2 drafts (including their change appendices).
Each line names where the change is handled.

N-Triples and N-Quads:
1. New productions `statement`, `directive`, `versionDirective`, `versionSpecifier` (`VERSION
   "1.2"`, case-sensitive in N-Triples, unlike Turtle) and the parser state item `curVersion` —
   `NTriples.Statement.version`, `setVersion`, `nt_version_case_sensitive`.
2. `object` gains `tripleTerm ::= '<<(' subject predicate object ')>>'` (object position only) —
   `NTriples.pObject`, `nt_ex5_triple_term`.
3. `LANGTAG` replaced by `LANG_DIR` (`@tag--ltr`, `@tag--rtl`); new requirements: language tag
   well-formed per BCP 47, direction `ltr` or `rtl`, datatype `rdf:dirLangString` —
   `langDirOf`, `Diff.langtag_to_lang_dir`, `Diff.lang_wellformedness_new`.
4. `PN_CHARS_U` loses `':'` (blank node labels such as `_:a:b` no longer allowed) —
   `Diff.bnode_colon_removed` (Observation 2).
5. Surrogate code points forbidden in documents and as escape values — `allScalar`, `unescape`,
   `Diff.surrogate_escapes_rejected`.
6. Canonical form rewritten: no `VERSION`; no `^^xsd:string`; lower-case `LANG_DIR`; ECHAR for
   BS, HT, LF, FF, CR, `"`, `\`; UCHAR (`\u`, upper-case hex) for other control characters, DEL
   and non-XML characters (1.1: "Characters MUST NOT be represented by UCHAR"); one space after
   `<<(`; the 1.1 rule "There MUST be no comments" is gone — `NTriples.canonChar`,
   `Diff.canonical_chars_changed` (Observations 5, 6).
7. Canonical N-Quads is new — `canonicalize (quads := true)`.
8. Media type gains `version` and `profile` parameters; new future-proofness section (parsers
   accept later versions) and section on non-conforming documents — `mediaType`, `FutureProof`.
9. Security and privacy considerations added (omitted: nothing checkable).

Turtle and TriG:
10. Directives `@version`, `VERSION` (`version`, `sparqlVersion`, `VersionSpecifier`: only
    single-line quoted strings) and state `curVersion` — `TurtleSyntax.pDirective`,
    `isVersionSpec`.
11. New tokens `<<`, `>>`, `<<(`, `)>>`, `~`, `{|`, `|}`; new productions `reifier`,
    `reifiedTriple`, `rtSubject`, `rtObject`, `tripleTerm`, `ttSubject`, `ttObject`,
    `annotation`, `annotationBlock`; `object` gains `tripleTerm` and `reifiedTriple`; `triples`
    gains `reifiedTriple predicateObjectList?`; `objectList` is `object annotation (',' object
    annotation)*` — `TurtleSyntax.pRT`, `pTT`, `pAnnotation`, `pObjectList`.
12. TriG `triplesOrGraph` gains `reifiedTriple predicateObjectList? '.'`; `triples2` unchanged —
    `TurtleSyntax.pBlock`.
13. `LANG_DIR` as in item 3; `@version` must not be read as `LANG_DIR` — `candidates` order.
14. Turtle `DOUBLE` [45] rewritten (same language as 1.1 [21]; TriG [50] keeps the 1.1 form) —
    `Diff.double_rewritten_same`.
15. Parser state grows from baseURI, namespaces, bnodeLabels, curSubject, curPredicate (and
    curGraph in TriG) to add curObject, curReifier, curTripleTerm, curVersion; new term
    constructors (VersionSpecifier, LANG_DIR with direction, reifier, tripleTerm, reifiedTriple,
    annotationBlock); new sections 7.3.1-7.3.4 — `TurtleEval.PState`, `TurtleLiteral.LState`
    (Observation 7).
16. Surrogates as item 5; media type `version`/`profile` parameters; future-proofness section.

RDF/XML:
17. `its:dir` (with `its:version`) for base direction, `rdf:version` attribute and `version`,
    `its-version`, `direction` accessors; literal events gain `literal-direction` —
    `Xml.elemCtx`, `Xml.mkLit`.
18. `rdf:parseType="Triple"` (`parseTypeTriplePropertyElt`, `parseTriple`) and the Triple Term
    Event; the `graph` accessor — `Xml.propElt`.
19. `rdf:annotation`, `rdf:annotationNodeID` on property elements, emitting
    `a rdf:reifies <<( s p o )>>` — `Xml.finish`.
20. The processing model emits terms and triples instead of N-Triples text — `Xml.parse`.

RDF Schema:
21. New: `rdf:dirLangString`, `rdf:JSON` (datatypes), `rdfs:Proposition` (class), `rdf:reifies`
    (property, domain `rdfs:Resource`, range `rdfs:Proposition`); sections on `rdf:HTML`,
    `rdf:XMLLiteral`, `rdf:JSON` made normative; vocabulary registry (Appendix B) —
    `Schema.newIn12`, `Schema.registry`.

## Coverage table

Section prefixes: NT = N-Triples, NQ = N-Quads, TTL = Turtle, TRIG = TriG, XML = RDF/XML,
SCH = RDF Schema. Unqualified Lean names are in `Base`.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| NT 2.1 | simple triples, one per line, comments, blank lines | NTriples.lex, NTriples.pDoc, NTriples.parse | full | EOL tokens merge blank lines |
| NT 2.2 | version announcement `VERSION "1.2"`, case-sensitive; curVersion | NTriples.Statement.version, NTriples.setVersion, NTriples.versions | full | nt_version_case_sensitive |
| NT 2.3 | IRIs: IRIREF, UCHAR, MUST be absolute and comply with generic IRI syntax | NTriples.iriTerm | parameter | IRI syntax check is `Params.isIri` |
| NT 2.4 | literals: string, `^^` datatype, LANG_DIR, default xsd:string, BCP 47 well-formedness, direction ltr/rtl | NTriples.literalTerm, langDirOf, bcp47WellFormed | full | BCP 47 ABNF of RFC 5646 2.1 translated; registry validity not required by the text |
| NT 2.5 | blank nodes: labels scoped to the document | NTriples.labelNode | full |  |
| NT 2.6 | triple terms `<<( s p o )>>` in object position | NTriples.pObject, NTriples.evalTerm | full |  |
| NT 3 | canonical form: no VERSION, single spaces, no comments, final EOL | NTriples.canonDoc, NTriples.canonicalize, NTriples.isCanonical | full | nt_ex5_canonical, c14n tests |
| NT 3 | canonical literals: ECHAR for \b \t \n \f \r \" \\, UCHAR (uppercase hex) for other controls and U+007F, native otherwise; no ^^xsd:string | NTriples.canonChar, NTriples.canonTerm | full | nt_canonical_literals |
| NT 3 | canonical language tag lower case, direction lower case | NTriples.lower, NTriples.dirText | full |  |
| NT 3 | canonical IRIs (no rule for UCHAR in IRIREF) | NTriples.canonTerm | informative | the text has no rule for IRIs in canonical form (the canonical constraints list layout, VERSION, xsd:string, HEX, LANG_DIR, STRING_LITERAL_QUOTE, EOL only); Obs. 6 records the choice made |
| NT 3 | canonical blank node labels | NTriples.canonTerm | informative | the text has no rule for blank node labels in canonical form; the labels of the input are kept (the test suite agrees) |
| NT 4 | conforming N-Triples document | NTriples.conforms | full |  |
| NT 4 | conforming canonical N-Triples document | NTriples.isCanonical | full |  |
| NT 4 | conforming N-Triples parser | NTriples.ConformingParser | full | stated as a Prop over `parse` |
| NT 4 | language IRI http://www.w3.org/ns/formats/N-Triples | NTriples.languageIri | full |  |
| NT 4.1 | future-proofness: parsers SHOULD accept later versions / MAY warn | NTriples.FutureProof, MediaType.versionLabel | parameter | 4.2 MUST stated as a property of any future recogniser reusing the media type; the order on version labels (`posterior`) is RDF 1.2 Concepts 2.1 and an argument; the saved text has no SHOULD/MAY-warn sentence for N-Triples |
| NT 5 | media type application/n-triples, UTF-8, `version` and `profile` parameters, text/plain only with escapes | MediaType.registered, MediaType.readNTriples, MediaType.utf8Decode, NTriples.textPlainOk | parameter | registration (application/n-triples; optional `version` and `profile` parameters), UTF-8 per RFC 3629 (translated), text/plain with US-ASCII only; the version labels of later specifications and the URI test (RFC 3986) are arguments; checks MediaType.utf8_examples, registered_examples |
| NT 5.1 | Unicode scalar values only (no surrogates), also as UCHAR values | allScalar, unescape, escape_surrogates | full |  |
| NT 6 | parsing: RDF term constructors for IRIREF, BLANK_NODE_LABEL, literal, tripleTerm | NTriples.evalTerm, NTriples.evalStatement | full |  |
| NT 6.4 | non-conforming documents: result not defined | Err | full | parsers return an error value |
| NT 7, 8 | privacy and security considerations | - | omitted | no requirement on documents or parsers that can be checked |
| NT 9 [1] | ntriplesDoc | NTriples.pDoc | full |  |
| NT 9 [2] | statement | NTriples.pStatement | full |  |
| NT 9 [3] | directive | NTriples.pStatement | full |  |
| NT 9 [4] | versionDirective | NTriples.pStatement | full |  |
| NT 9 [5] | versionSpecifier | NTriples.Tok.str | full |  |
| NT 9 [6] | triple | NTriples.pStatement | full |  |
| NT 9 [7] | subject | NTriples.pSubject | full |  |
| NT 9 [8] | predicate | NTriples.pPredicate | full |  |
| NT 9 [9] | object | NTriples.pObject | full |  |
| NT 9 [10] | literal | NTriples.pObject | full |  |
| NT 9 [11] | tripleTerm | NTriples.pObject | full |  |
| NT 9 [13] | IRIREF | IRIREF | full | Base |
| NT 9 [14] | BLANK_NODE_LABEL | BLANK_NODE_LABEL | full | Base |
| NT 9 [15] | LANG_DIR | LANG_DIR | full | Base |
| NT 9 [16] | STRING_LITERAL_QUOTE | STRING_LITERAL_QUOTE | full | Base |
| NT 9 [17] | UCHAR | UCHAR | full | Base |
| NT 9 [18] | ECHAR | ECHAR | full | Base |
| NT 9 [19] | PN_CHARS_BASE | PN_CHARS_BASE | full | Base |
| NT 9 [20] | PN_CHARS_U | PN_CHARS_U | full | Base |
| NT 9 [21] | PN_CHARS | PN_CHARS | full | Base |
| NT 9 [22] | HEX | HEX | full | Base |
| NT 9 [23] | EOL | EOL | full | Base |
| NT 9 | white space between terminals; "#" comments outside IRIs and strings; longest match | NTriples.skipBlank, NTriples.candidates, pickLongest | full |  |
| NT App. E | changes from 1.1 (backward compatibility claim) | Diff.bnode_colon_removed | full | Obs. 2: claim fails for `_:a:b` |
| NQ 2 | quads: optional graph label (IRI or blank node), default graph | NTriples.pGraphLabel, NTriples.parseQuads | full | nq_examples |
| NQ 2.x | version announcement, literals, triple terms (as N-Triples) | NTriples.parseQuads | full | shared code |
| NQ 3 | canonical N-Quads (as N-Triples, graph label followed by one space) | NTriples.canonicalize (quads := true) | full | Obs. 5 on the white-space sentence |
| NQ 4 | conforming document, canonical document, parser; language IRI | NTriples.conformsQuads, NTriples.languageIriQuads | full |  |
| NQ 4.1 | future-proofness | NTriples.FutureProof, MediaType.versionLabel | parameter | as N-Triples |
| NQ 5 | media type application/n-quads, parameters | MediaType.registered, MediaType.readNQuads, MediaType.utf8Decode | parameter | as N-Triples (application/n-quads) |
| NQ 6 | parsing to an RDF dataset | NTriples.parseQuads, Quad | full |  |
| NQ 7, 8 | privacy and security considerations | - | omitted | as N-Triples |
| NQ 9 [1] | nquadsDoc | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [2] | statement | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [3] | directive | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [4] | versionDirective | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [5] | versionSpecifier | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [6] | quad | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [7] | subject | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [8] | predicate | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [9] | object | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [10] | graphLabel | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [11] | literal | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [12] | tripleTerm | NTriples.pDoc / pStatement (quads := true) | full |  |
| NQ 9 [14]-[24] | terminals IRIREF ... EOL (same as N-Triples) | Base terminals | full |  |
| TTL 2.1-2.3 | simple triples, predicate lists `;`, object lists `,` | TurtleSyntax.pPOL, TurtleEval.evalPOL | full | ttl_lists_equivalent |
| TTL 2.4 | version announcement: `VERSION`/`@version`, case of keywords, only quoted single-line strings | TurtleSyntax.pDirective, TurtleSyntax.isVersionSpec, TurtleEval.turtleVersions | full | ttl_version_examples, version-bad tests |
| TTL 2.5 | IRIs: IRIREF, prefixed names, relative IRIs, `a` | TurtleEval.iriRef, TurtleEval.pname, TurtleSyntax.pVerb | parameter | resolution (RFC 3986) is `Params.resolve` |
| TTL 2.6 | literals: quoted, long, LANG_DIR, `^^`, numbers, booleans | TurtleEval.evalLiteral | full | ttl_literals |
| TTL 2.7 | blank nodes: labels, `[]`, property lists | TurtleEval.evalBNode, TurtleEval.evalObj | full | ttl_blank_nodes |
| TTL 2.8 | nesting unlabeled blank nodes | TurtleEval.evalObj | full |  |
| TTL 2.9 | collections | TurtleEval.evalColl | full | Obs. 8 |
| TTL 2.10 | triple terms `<<( )>>` (object only; subject IRI or blank node) | TurtleSyntax.pTT, TurtleEval.evalObj | full |  |
| TTL 2.11 | reified triples `<< s p o ~ r >>` = `r rdf:reifies <<( s p o )>>` | TurtleSyntax.pRT, TurtleEval.evalObj | full | ttl_reified_triples |
| TTL 2.11.1 | annotation syntax: reifiers `~`, blocks `{\| \|}`, expansion | TurtleSyntax.pAnnotation, TurtleEval.evalAnn | full | ttl_annotations |
| TTL 3 | examples (section 3) | Examples.ttl_section3 | full |  |
| TTL 4 | conformance: document, parser, language IRI | TurtleEval.conformsTurtle, TurtleEval.turtleLanguageIri | full |  |
| TTL 4.1 | future-proofness | TurtleEval.FutureProof, MediaType.versionLabel | parameter | 5.2 requirement on future formats, quantified over any recogniser; the order on version labels (`greater`) is RDF 1.2 Concepts and an argument |
| TTL 5 | media type text/turtle, UTF-8, version/profile parameters | MediaType.registered, MediaType.readTurtle, MediaType.utf8Decode | parameter | text/turtle, `version` and `profile` parameters, UTF-8 (RFC 3629, translated); version labels of later specifications and the URI test are arguments |
| TTL 6.1 | white space, comments | TurtleSyntax.skipWsAux | full |  |
| TTL 6.2 | Unicode scalar values only | allScalar | full |  |
| TTL 6.3 | IRI references: absolute after resolution, UCHAR, generic syntax | TurtleEval.iriRef | parameter | `Params.resolve`, `Params.isIri` |
| TTL 6.4 | escape sequences: numeric (no surrogates), string, reserved character escapes; table | unescape, escape_examples, escape_surrogates | full |  |
| TTL 6.5 | grammar notes 1-7 (keywords case, `a`, `true`/`false`, sign, whitespace in tokens, longest match) | TurtleSyntax.candidates, Examples.ttl_keywords | full | Obs. 9 on note 7 |
| TTL 7.1 | parser state: baseURI, namespaces, bnodeLabels, curSubject, curPredicate, curObject, curReifier, curTripleTerm, curVersion | TurtleEval.PState, TurtleLiteral.LState | full | TurtleLiteral holds the five current-term items |
| TTL 7.2 | RDF term constructors (IRIREF, PNAME, literals, LANG_DIR, BLANK_NODE_LABEL, ANON, VersionSpecifier, reifier, tripleTerm, reifiedTriple, annotationBlock) | TurtleEval.evalIri, evalLiteral, evalBNode, evalRId | full |  |
| TTL 7.3 | triple production; 7.3.1 reifiers; 7.3.2 reified triples; 7.3.3 annotations; 7.3.4 annotation blocks; 7.3.5 property lists; 7.3.6 collections | TurtleEval.evalObjs, evalAnn, evalObj, evalColl; TurtleLiteral.parseTurtleLiteral | simplified | Obs. 7: the literal reading (TurtleLiteral) contradicts the examples; TurtleEval follows the examples and the tests |
| TTL 7.4 | parsing example (Example 43) | Examples.ttl_ex43 | full |  |
| TTL 8 | grammar (EBNF notation, keywords case-insensitive except @ forms) | TurtleSyntax.candidates | full |  |
| TTL 8 [1] | turtleDoc | TurtleSyntax.pDoc | full |  |
| TTL 8 [2] | statement | TurtleSyntax.pStatement | full |  |
| TTL 8 [3] | directive | TurtleSyntax.pDirective | full |  |
| TTL 8 [4] | prefixID | TurtleSyntax.pDirective | full |  |
| TTL 8 [5] | base | TurtleSyntax.pDirective | full |  |
| TTL 8 [6] | version | TurtleSyntax.pDirective | full |  |
| TTL 8 [7] | sparqlPrefix | TurtleSyntax.pDirective | full |  |
| TTL 8 [8] | sparqlBase | TurtleSyntax.pDirective | full |  |
| TTL 8 [9] | sparqlVersion | TurtleSyntax.pDirective | full |  |
| TTL 8 [10] | VersionSpecifier | TurtleSyntax.isVersionSpec | full |  |
| TTL 8 [11] | triples | TurtleSyntax.pTriples | full |  |
| TTL 8 [12] | predicateObjectList | TurtleSyntax.pPOL | full |  |
| TTL 8 [13] | objectList | TurtleSyntax.pObjectList | full |  |
| TTL 8 [14] | verb | TurtleSyntax.pVerb | full |  |
| TTL 8 [15] | subject | TurtleSyntax.pNode | full |  |
| TTL 8 [16] | predicate | TurtleSyntax.tokIri | full |  |
| TTL 8 [17] | object | TurtleSyntax.pNode | full |  |
| TTL 8 [18] | literal | TurtleSyntax.pLiteral | full |  |
| TTL 8 [19] | blankNodePropertyList | TurtleSyntax.pNode | full |  |
| TTL 8 [20] | collection | TurtleSyntax.pItems | full |  |
| TTL 8 [21] | NumericLiteral | TurtleSyntax.pLiteral | full |  |
| TTL 8 [22] | RDFLiteral | TurtleSyntax.pLiteral | full |  |
| TTL 8 [23] | BooleanLiteral | TurtleSyntax.pLiteral | full |  |
| TTL 8 [24] | String | TurtleSyntax.pLiteral | full |  |
| TTL 8 [25] | iri | TurtleSyntax.tokIri | full |  |
| TTL 8 [26] | PrefixedName | TurtleSyntax.tokIri | full |  |
| TTL 8 [27] | BlankNode | TurtleSyntax.pNode | full |  |
| TTL 8 [28] | reifier | TurtleSyntax.pRId | full |  |
| TTL 8 [29] | reifiedTriple | TurtleSyntax.pRT | full |  |
| TTL 8 [30] | rtSubject | TurtleSyntax.pRT | full |  |
| TTL 8 [31] | rtObject | TurtleSyntax.pRT | full |  |
| TTL 8 [32] | tripleTerm | TurtleSyntax.pTT | full |  |
| TTL 8 [33] | ttSubject | TurtleSyntax.pTT | full |  |
| TTL 8 [34] | ttObject | TurtleSyntax.pTT | full |  |
| TTL 8 [35] | annotation | TurtleSyntax.pAnnotation | full |  |
| TTL 8 [36] | annotationBlock | TurtleSyntax.pAnnotation | full |  |
| TTL 8 [38] | IRIREF | IRIREF | full |  |
| TTL 8 [39] | PNAME_NS | TurtleSyntax.PNAME_NS | full |  |
| TTL 8 [40] | PNAME_LN | TurtleSyntax.PNAME_LN | full |  |
| TTL 8 [41] | BLANK_NODE_LABEL | BLANK_NODE_LABEL | full |  |
| TTL 8 [42] | LANG_DIR | LANG_DIR | full |  |
| TTL 8 [43] | INTEGER | TurtleSyntax.INTEGER | full |  |
| TTL 8 [44] | DECIMAL | TurtleSyntax.DECIMAL | full |  |
| TTL 8 [45] | DOUBLE | TurtleSyntax.DOUBLE | full |  |
| TTL 8 [46] | EXPONENT | TurtleSyntax.EXPONENT | full |  |
| TTL 8 [47] | STRING_LITERAL_QUOTE | STRING_LITERAL_QUOTE | full |  |
| TTL 8 [48] | STRING_LITERAL_SINGLE_QUOTE | TurtleSyntax.STRING_LITERAL_SINGLE_QUOTE | full |  |
| TTL 8 [49] | STRING_LITERAL_LONG_SINGLE_QUOTE | TurtleSyntax.STRING_LITERAL_LONG_SINGLE_QUOTE | full |  |
| TTL 8 [50] | STRING_LITERAL_LONG_QUOTE | TurtleSyntax.STRING_LITERAL_LONG_QUOTE | full |  |
| TTL 8 [51] | UCHAR | UCHAR | full |  |
| TTL 8 [52] | ECHAR | ECHAR | full |  |
| TTL 8 [53] | WS | WS | full |  |
| TTL 8 [54] | ANON | TurtleSyntax.ANON | full |  |
| TTL 8 [55] | PN_CHARS_BASE | PN_CHARS_BASE | full |  |
| TTL 8 [56] | PN_CHARS_U | PN_CHARS_U | full |  |
| TTL 8 [57] | PN_CHARS | PN_CHARS | full |  |
| TTL 8 [58] | PN_PREFIX | TurtleSyntax.PN_PREFIX | full |  |
| TTL 8 [59] | PN_LOCAL | TurtleSyntax.PN_LOCAL | full |  |
| TTL 8 [60] | PLX | TurtleSyntax.PLX | full |  |
| TTL 8 [61] | PERCENT | TurtleSyntax.PERCENT | full |  |
| TTL 8 [62] | HEX | HEX | full |  |
| TTL 8 [63] | PN_LOCAL_ESC | TurtleSyntax.PN_LOCAL_ESC | full |  |
| TTL App. A | embedding in HTML (non-normative) | - | informative | non-normative; Examples 44, 45 not checked |
| TTL App. B | media type registration | TurtleEval.turtleMediaType, MediaType.registered, MediaType.readTurtle | parameter | registration form as TTL 5 |
| TTL 9, 10 | privacy and security considerations | - | omitted |  |
| TRIG 2 | graph statements, default graph `{}`, `GRAPH` keyword, blank node graph labels, shared blank nodes | TurtleSyntax.parseTrig, TurtleEval.evalTrigStatement | full | trig_examples, trig_shared_bnode |
| TRIG 3 | conformance, language IRI | TurtleEval.conformsTrig, TurtleEval.trigLanguageIri | full |  |
| TRIG 3.1 | future-proofness | TurtleEval.FutureProof, MediaType.versionLabel | parameter | as Turtle 5.2 |
| TRIG 4.1-4.4 | white space, comments, IRI references, escapes (as Turtle) | shared Turtle code | full | Obs. 19 on 4.4 |
| TRIG 4.5 | grammar notes | TurtleSyntax.candidates | full |  |
| TRIG 5.1 | parser state (Turtle state plus curGraph) | TurtleEval.PState.curGraph | full | Obs. 19 |
| TRIG 5.2-5.3 | term constructors and triple/quad production, graph label sets curGraph | TurtleEval.setGraph, TurtleEval.runTrig | full |  |
| TRIG 6 | media type application/trig | TurtleEval.trigMediaType, MediaType.registered, MediaType.readTrig | parameter | as Turtle |
| TRIG 4.5 [1] | trigDoc | TurtleSyntax.pTrigDoc | full |  |
| TRIG 4.5 [2] | block | TurtleSyntax.pBlock | full |  |
| TRIG 4.5 [3] | triplesOrGraph | TurtleSyntax.pBlock | full |  |
| TRIG 4.5 [4] | triples2 | TurtleSyntax.pBlock | full |  |
| TRIG 4.5 [5] | wrappedGraph | TurtleSyntax.pWrappedGraph | full |  |
| TRIG 4.5 [6] | triplesBlock | TurtleSyntax.pTriplesBlock | full |  |
| TRIG 4.5 [7] | labelOrSubject | TurtleSyntax.pBlock | full |  |
| TRIG 4.5 [8]-[41] | productions shared with Turtle (directive ... annotationBlock) | TurtleSyntax (shared) | full |  |
| TRIG 4.5 [43]-[68] | terminals shared with Turtle; DOUBLE [50] written as in RDF 1.1 | TurtleSyntax.DOUBLE_TRIG | full | Diff.double_rewritten_same |
| XML 2.1-2.7 | node and property elements, multiple/empty property elements, property attributes, rdf:RDF, xml:lang | Xml.nodeElt, Xml.propElt, Xml.elemCtx | full | examples 7-8 (harness) |
| XML 2.8 | its:dir base direction (with rdf:version "1.2") | Xml.elemCtx, Xml.mkLit | full | xml_examples (Example 9); Obs. 14 |
| XML 2.9 | rdf:parseType="Literal" | Xml.propElt | parameter | XPath serialisation is `XParams.xmlLiteral` |
| XML 2.10-2.17 | rdf:datatype, rdf:nodeID, parseType Resource, property attributes on empty elements, typed nodes, rdf:ID/xml:base, rdf:li, parseType Collection | Xml.propElt, Xml.chain | full | Examples 10-20 (harness), 19-20 in repo |
| XML 2.18 | reification with rdf:ID | Xml.reify | full | Example 21 |
| XML 2.19 | triple terms: rdf:parseType="Triple" | Xml.propElt | simplified | Obs. 15: content read as one nodeElement |
| XML 2.20 | annotations: rdf:annotation, rdf:annotationNodeID | Xml.finish | full | Examples 23, 24 |
| XML 3 | conformance; 3.1 media type; version announcement required for 1.2 features | Xml.conforms | simplified | Obs. 14: version requirement not enforced (tests process 1.2 features without it) |
| XML 3.2-3.4 | non-conformant documents, privacy, security | - | informative | 3.2 leaves the result for non-conformant documents undefined (no requirement), 3.3 and 3.4 are non-normative and state no requirement |
| XML 4.1 | RDF namespace and vocabulary | Xml.coreSyntaxTerms, Schema.xmlVocabulary | full | Obs. 12 |
| XML 4.2 | identifiers: QName to IRI, rdf:ID to IRI, blank node identifiers distinct from generated ones | Xml.idIri, Xml.xlabel, Xml.xfresh | full |  |
| XML 4.3 | resolving IRIs (XML Base, RFC 3986) | XParams.P.resolve | parameter |  |
| XML 4.4 | constraint-id (unique rdf:ID per base) | Xml.idIri | full |  |
| XML 5.1.1-5.1.2 | root and element events: accessors, xml:lang, its:dir, its:version, reserved names, inheritance | Xml.elemCtx, Xml.Ctx | simplified | Obs. 14; prefixes other than xml: starting with "xml" not modelled |
| XML 5.1.3-5.1.10 | end element, attribute (IRI of non-namespaced attributes), text, IRI, triple term, blank node, literal, typed literal events | Xml.attrIri, Xml.mkLit, Term | full |  |
| XML 5.2 | information set mapping | Xml.Node | parameter | XML parsing delegated; tree input |
| XML 5.3 | grammar notation | - | full | read into the functions |
| XML 6.2.1 | grammar start: doc or nodeElement | Xml.parse, XmlEmbedded.parseEmbedded | full | standalone start (doc or nodeElement) and embedded start at nodeElementList with the base IRI taken from the container (XmlEmbedded.embedded_example); the start at Element Event RDF is Xml.parse |
| XML 6.2.2 | coreSyntaxTerms | Xml.coreSyntaxTerms | full | Obs. 12: 6.1 version chosen |
| XML 6.2.3 | syntaxTerms | Xml.coreSyntaxTerms | full |  |
| XML 6.2.4 | oldTerms | Xml.oldTerms | full |  |
| XML 6.2.5 | nodeElementIRIs | Xml.nodeElementIRI | full |  |
| XML 6.2.6 | propertyElementURIs | Xml.propertyElementIRI | full |  |
| XML 6.2.7 | propertyAttributeIRIs | Xml.propertyAttrIRI | full |  |
| XML 6.2.8 | doc | Xml.parse | full |  |
| XML 6.2.9 | RDF | Xml.parse | full |  |
| XML 6.2.10 | nodeElementList | Xml.nodeKids, nodeSeq | full |  |
| XML 6.2.11 | nodeElement | Xml.nodeElt | full |  |
| XML 6.2.12 | ws | Xml.isWsText | full |  |
| XML 6.2.13 | propertyEltList | Xml.propList | full |  |
| XML 6.2.14 | propertyElt (rdf:li expansion) | Xml.propElt | full |  |
| XML 6.2.15 | resourcePropertyElt | Xml.propElt | full | Obs. 16 |
| XML 6.2.16 | literalPropertyElt | Xml.propElt | full |  |
| XML 6.2.17 | parseTypeLiteralPropertyElt | Xml.propElt | parameter | non-normative section; serialisation delegated |
| XML 6.2.18 | parseTypeResourcePropertyElt | Xml.propElt | full |  |
| XML 6.2.19 | parseTypeTriplePropertyElt | Xml.propElt | simplified | Obs. 15 |
| XML 6.2.20 | parseTypeCollectionPropertyElt | Xml.propElt, chain | full | Obs. 16 |
| XML 6.2.21 | parseTypeOtherPropertyElt | Xml.propElt | full |  |
| XML 6.2.22 | emptyPropertyElt | Xml.propElt, propAttrs | full | Obs. 17 |
| XML 6.2.23 | idAttr | Xml.idIri | full |  |
| XML 6.2.24 | nodeIdAttr | Xml.xlabel | full |  |
| XML 6.2.25 | aboutAttr | Xml.nodeElt | full |  |
| XML 6.2.26 | annotationAttr | Xml.finish | full |  |
| XML 6.2.27 | annotationNodeIDAttr | Xml.finish | full |  |
| XML 6.2.28 | propertyAttr | Xml.propAttrs | full |  |
| XML 6.2.29 | resourceAttr | Xml.propElt | full |  |
| XML 6.2.30 | datatypeAttr | Xml.propElt | full |  |
| XML 6.2.31 | parseLiteral | Xml.propElt | full |  |
| XML 6.2.32 | parseResource | Xml.propElt | full |  |
| XML 6.2.33 | parseTriple | Xml.propElt | full |  |
| XML 6.2.34 | parseCollection | Xml.propElt | full |  |
| XML 6.2.35 | parseOther | Xml.propElt | simplified | Obs. 15 |
| XML 6.2.36 | IRI | Xml.Text | full |  |
| XML 6.2.37 | literal | Xml.XParams.xmlLiteral | parameter |  |
| XML 6.2.38 | rdf-id | Xml.NCName | full |  |
| XML 6.3 | reification rules | Xml.reify | full |  |
| XML 6.4 | list expansion rules (li-counter) | Xml.propElt, Xml.natText | full |  |
| XML 7 | serializing an RDF graph to RDF/XML | XmlEmbedded.splitIri, XmlEmbedded.serialisable, XmlEmbedded.syntaxTerms, XmlEmbedded.NoWhitespaceProcessing | parameter | the graphs that cannot be serialised, the recommended QName split and the whitespace note are translated; the XSD whitespace facets are an argument; the serialiser itself is not specified by the text |
| XML 8, App. C | SVG, RELAX NG schema (non-normative) | - | informative | non-normative |
| SCH 2.1 | classes rdfs:Resource, Class, Literal, Datatype, rdf:Property (statements) | Schema.schemaStatements | full |  |
| SCH 2.2 | rdfs:range, rdfs:domain, rdf:type, rdfs:subClassOf, rdfs:subPropertyOf (statements) | Schema.schemaStatements | full | their meaning: RDF 1.2 Semantics (not translated here) |
| SCH 2.3 | documentation properties (statements) | Schema.schemaStatements | full |  |
| SCH 2.4 | using domain and range (informal guidance) | - | informative | non-normative section, no requirement |
| SCH 3.1-3.5 | datatypes rdf:langString, rdf:dirLangString (new), rdf:HTML, rdf:XMLLiteral, rdf:JSON (new) | Schema.schemaStatements, Schema.newIn12 | full | Obs. 13 |
| SCH 3.6 | RDF-compatible XSD datatypes list | Schema.rdfCompatibleXsd | full | the 39 local names listed, in the order of the list (Schema.rdfCompatibleXsd_count) |
| SCH 4 | collections vocabulary | Schema.schemaStatements | full |  |
| SCH 5 | triple-term reification: rdfs:Proposition, rdf:reifies (new) | Schema.newIn12, Schema.semantics_axioms_in_schema | full | Obs. 13 |
| SCH 6 | rdf:value | Schema.schemaStatements | full |  |
| SCH 7 | legacy vocabularies (containers, old-style reification) | Schema.schemaStatements | full | non-normative section, statements kept |
| SCH 8 | summary tables | Schema.table82 | full | table_matches_prose |
| SCH App. A, B | rdfs vocabulary index, rdf: registry | Schema.registry | full | Obs. 12 |

## Validation

- Compilation: every file compiled one at a time in dependency order (Base, NTriples,
  TurtleSyntax, TurtleEval, TurtleLiteral, Examples, Diff, Xml, XmlChecks, Schema,
  SuiteNTriples, SuiteTurtle, then `Rdf12Syntax.lean`), with `lake env lean -j 1` to `.olean`.
  All checks are `decide +kernel` (no `native_decide`).
- Document examples (`Examples.lean`, expected values from the document text): N-Triples
  Examples 1, 2, 3, 5, 7 conform with the stated triple counts, Example 5's triple term and
  canonical form; Example 6 does not conform (Observation 3) and its `@en-ltr` line gives no
  direction (Observation 4); N-Triples examples give the same triples through the Turtle parser
  (NT 1 claim); N-Quads Examples 1-3, 5, 6. Turtle: Example 1 (nine triples), 3/4, 5/6, 10/11
  ("equivalent"), 7/8 (version forms), 12 (IRIs in its comments), 13-16 (literals), 17-21 (blank
  nodes, collections), 22-25 (triple terms and reified triples; "None of the examples asserts
  that :employee38 has a :jobTitle"), 26-34 (annotations against their printed expansions,
  "the graph contains four triples"), 35-42 (section 3), 43 (7.4 narration), keyword and sign
  notes. TriG Examples 1-3 (Example 3 "contains a same data as the previous example"; shared
  blank node). Not checked: N-Triples/N-Quads Example 4, Turtle Example 9 (HTTP messages),
  Turtle Example 2 (a layout variant), Turtle Examples 44, 45 (HTML embedding, non-normative).
- RDF/XML (`XmlChecks.lean`): the linked example files 9, 19, 20, 21, 22, 23, 24 give the linked
  N-Triples outputs; tests `dir-02`, `tt-06`, `an-reif-01` give their outputs; negative tests
  `tt-07`, `tt-08` are rejected.
- Test suite sample in the repository: 35 N-Triples/N-Quads cases (20 syntax, 6 N-Quads syntax,
  9 canonicalisation) and 39 Turtle/TriG cases (19 syntax, 12 evaluation, 4 TriG syntax, 4 TriG
  evaluation), each stating the manifest's expected outcome.
- Whole suites (scratch harness `harness/run.lean` and `harness/xml.lean` in the scratch
  directory, run with `#eval`, not in the repository; base IRI = URL of the test file):
  N-Triples syntax 34/34, N-Quads syntax 31/31, N-Triples canonicalisation 41/41, N-Quads
  canonicalisation 41/41, Turtle syntax 77/77, Turtle evaluation 32/32, TriG syntax 38/38, TriG
  evaluation 26/26. RDF/XML 30/31 (fails `rdf12-xml-tt-01`, Observation 15; the three
  `parseType="Literal"` tests run with the serialisation parameter set to the expected string).
  All 18 RDF/XML example input/output pairs linked from the document pass (Example 10 with the
  serialisation parameter set likewise).
- The word-for-word reading of Turtle 7.3 (`TurtleLiteral`) on the 32 Turtle evaluation tests:
  20 agree, 12 differ (`rt-02`, `rt-04`, `rt-06`, `rt-08`, `bnode-02`, `tt-01`..`tt-05`,
  `reified-triples-annotation-01`, `-03`): each has a triple term or a reified triple in object
  position (inside an annotation block in the last two); the 20 others have reified triples only
  in subject position or no triple terms at all (Observation 7).
- `#print axioms` (scratch file) on `main_checks`, the example, diff, XML, schema and suite
  theorems: only `propext`, `Classical.choice`, `Quot.sound`, or none.

## Stated claims not proved

- N-Triples 1 / N-Quads 1: "When parsed by a Turtle parser, data in the N-Triples format will
  produce exactly the same triples as a parser for the N-Triples language" — checked on the
  N-Triples examples only (`nt_examples_same_in_turtle`), not proved in general.
- Change appendices of all four text syntaxes: "any document complying with the old version
  complies with the new version, and parses to the same graph" — refuted for N-Triples and
  N-Quads by one document (Observation 2); for Turtle and TriG not proved.
- N-Triples 3: "the canonical form of N-Triples provides a unique syntactic representation of
  any triple" — not proved (`canonicalize` is a function, but uniqueness across documents with
  different blank node labels is not claimed by the code and not true for labels).
- Turtle `DOUBLE` [45] and TriG/RDF 1.1 [50] denote the same language — checked on 14 samples
  (`Diff.double_rewritten_same`), not proved.
- RDF/XML 4.2: "Triple terms can only act as object nodes" — true of `Xml.parse` by construction,
  not stated as a theorem.
- RDF Schema statements about meaning ("If a class C is a subclass of a class C', then all
  instances of C will also be instances of C'", transitivity) belong to RDF 1.2 Semantics and are
  not translated.

## Observations

1. Grammar numbering gaps. Quote: N-Triples "[11] tripleTerm ... [13] IRIREF"; N-Quads "[12]
   tripleTerm ... [14] IRIREF"; Turtle "[36] annotationBlock ... [38] IRIREF"; TriG "[41] ...
   [43] IRIREF"; TriG also names [4] `triples2` and [16] `triples`. Section: the grammar sections.
   Choice: numbers kept as printed. Rating: none.
2. Backward compatibility of N-Triples and N-Quads. Quote (N-Triples App. E, non-normative):
   "This extension is fully backward compatible: any document complying with the old version
   complies with the new version, and parses to the same graph." RDF 1.1 N-Triples `PN_CHARS_U`
   included `':'`; RDF 1.2 removed it, so `_:a:b <http://a/p> <http://a/o> .` is an RDF 1.1
   N-Triples document and not an RDF 1.2 one (`Diff.bnode_colon_removed`). The N-Quads change
   log records the removal next to the same claim. Choice: the 1.2 grammar. Rating: narrow
   (non-normative appendix; the removal follows RDF 1.1 erratum 30 and the test suite).
3. N-Triples Example 6 is not N-Triples. Quote: `"This is a multi-line literal with many
   quotation marks (""""") and two apostrophes ('')." .` inside "Example 6: Literals in
   N-Triples" (section 2.4); `STRING_LITERAL_QUOTE` ([16]) excludes unescaped `"`
   (`nt_ex6_not_conforming`). Choice: the grammar. Rating: narrow (example; the Turtle original
   is a long string).
4. N-Triples Example 6, comment "literal with a language tag and an initial text direction" on
   `"That Seventies Show"@en-ltr`: with one hyphen `LANG_DIR` gives the language tag `en-ltr`
   (well-formed BCP 47: language `en`, extlang `ltr`) and no direction
   (`nt_ex6_en_ltr_is_not_directional`). Choice: the grammar. Rating: narrow (example).
5. Canonical N-Quads white space. Quote (N-Quads 3): "White space MUST NOT be used except after
   subject, predicate, object, and graphLabel, any of which MUST be a single space." N-Triples 3
   has "and the terminal <<(" in the same sentence, and N-Quads says it "extends Canonical
   N-Triples". Read literally, `<<( _:a ...` is not canonical N-Quads. Choice: the N-Triples rule
   (the c14n tests agree). Also: the 1.1 rule "There MUST be no comments" is absent from both 1.2
   lists, so nothing excludes a trailing comment; choice: no comments ("unique syntactic
   representation"). Rating: narrow.
6. Canonical IRIs. Quote (N-Triples 3): "Each code point can be represented by only one of
   UCHAR, ECHAR, or unencoded character", but the rules choosing among them are given only
   "Within STRING_LITERAL_QUOTE"; RDF 1.1 said "Characters MUST NOT be represented by UCHAR"
   everywhere. For `IRIREF` no representation is fixed. Choice: native characters. Rating:
   narrow (ambiguity).
7. Turtle 7.3 parser state. Quotes (7.1): "The curSubject is bound to the subject, rtSubject,
   ttSubject, blankNodePropertyList, collection,and annotationBlock productions"; "Term
   Constructors can create a stack of these values indicated by using language such as "records
   the curSubject and curPredicate.""; (7.3) "The verb production sets the curPredicate ...
   Each object N in the document produces an RDF triple: curSubject curPredicate N"; (7.3.2)
   "Beginning the reifiedTriple production records the curTripleTerm ... Finishing the
   reifiedTriple production, if the curReifier is not set, it is assigned a fresh RDF blank
   node". Neither 7.3.2 nor the tripleTerm constructor records and restores curSubject and
   curPredicate, which `rtSubject`/`ttSubject` and the inner `verb` overwrite; and 7.3.2 never
   clears curReifier, so a nested reified triple without `~` reuses the inner reifier. Read
   literally (`TurtleLiteral`), Example 22 gives `_:e38 :jobTitle <<( _:e38 :jobTitle
   "Designer" )>>` instead of `_:anno rdf:reifies <<( ... )>>`
   (`literal_reading_differs_triple_term`), an object-position reified triple gives
   `:s :p _:r` (`literal_reading_differs_reified`), and 12 of 32 evaluation tests fail; the
   reading agrees on all annotation examples. Also 7.3.4 "The curSubject is taken from the
   curReifier Finishing the annotationBlock production ..." (missing full stop; the restore of
   curSubject is left to 7.3.3), and `triples ::= reifiedTriple predicateObjectList?` never sets
   curSubject. TriG 5.1 lists `tripleTerm` among the curSubject bindings, Turtle does not.
   Choice: `TurtleEval` evaluates each node with its own subject and predicate (the examples'
   and the tests' meaning). Rating: possible defect in normative text.
8. Collections. Quote (Turtle 7.3.6): "For each object object[n] after the first produces a
   triple:object[n-1] rdf:rest object[n]". The `rdf:rest` triples link the list nodes, not the
   objects. Choice: list nodes. Rating: narrow (known from RDF 1.1, TTL-1 of that audit).
9. `"A"@version`. Quote (Turtle grammar note 7): "The strings '@prefix', '@base', and
   '@version' match the pattern for LANG_DIR ... This specification does not define whether a
   quoted literal followed by either of these tokens (e.g., "A"@base) is in the Turtle
   language." versus App. change list: "this also includes a provision that @version does not
   match LANG_DIR". Choice: the keyword wins (all three are directives, never language tags).
   Rating: narrow (ambiguity, the two passages disagree for `@version`).
10. Ill-formed datatypes. The N-Triples tests `ntriples-langdir-bad-3`, `-5` reject
    `"x"^^rdf:langString` and `"x"^^rdf:dirLangString`; neither N-Triples nor Turtle says so.
    Choice: RDF 1.2 Concepts literal well-formedness (`litWf`). Rating: narrow.
11. Number prose. Quote (Turtle 2.6.2): "the mantissa matches one of these regular expressions:
    "[+-]?[0-9]+\.[0-9]+", "[+-]?\.[0-9]+", or "[+-]?[0-9]"" — the third lacks `+`, and `1.e3`
    (grammar [45]) matches none. Choice: grammar. Rating: narrow (non-normative prose; known from
    RDF 1.1).
12. RDF vocabulary lists. Quote (RDF/XML 6.1 summary): "coreSyntaxTerms rdf:RDF | rdf:ID |
    rdf:about | rdf:annotation | rdf:annotationNodeID | rdf:parseType | ..." versus 6.2.2:
    "rdf:RDF | rdf:ID | rdf:about | rdf:parseType | rdf:resource | rdf:nodeID | rdf:datatype |
    rdf:version". With 6.2.2, `rdf:annotation` is a `propertyAttributeIRI` and an annotation on a
    node element becomes an ordinary literal triple (`core_syntax_terms_disagree`). The summary
    also omits productions 6.2.26-6.2.27. RDF/XML 4.1 "The RDF Vocabulary ... consists of the
    following names only" lacks `reifies`, `langString`, `dirLangString`, `HTML`, `JSON`; the
    Schema registry ("lists all the IRIs defined in the rdf: namespace") lacks the twelve RDF/XML
    syntax names and `_n` (`registry_vs_xml_vocabulary`). Choice: the 6.1 list (it agrees with
    the RELAX NG schema). Rating: possible defect in normative text (6.2.2 versus 6.1); the list
    differences narrow.
13. Schema versus Semantics. RDF Schema 3.2/3.5: "rdf:dirLangString is an instance of
    rdfs:Datatype and a subclass of rdfs:Literal", likewise `rdf:JSON`; RDF 1.2 Semantics has no
    axiom for any of the five RDF datatypes (only conditions for recognised datatypes), and its RDF
    vocabulary omits `rdf:JSON`, `rdf:HTML`, `rdf:XMLLiteral` (`schema_beyond_semantics`). All
    Semantics axioms are Schema statements (`semantics_axioms_in_schema`). Also 5.1
    "rdfs:Proposition is the class of propositions" and 5.2 "associate a resource with a
    proposition" versus 8.1/8.2 "The class of reified triples", "Associates a resource with a
    reified triple". Choice: statements as written. Rating: narrow.
14. `rdf:version` and `its:dir` in RDF/XML. Quotes (5.1.2): "version — Set from the
    ·attributes· as described above", but nothing above describes `rdf:version`; production RDF
    requires "attributes == set()" while Examples 9 and 22 put `rdf:version` on `rdf:RDF`; the
    Root Event (5.1.1) has no version accessor; "its-version ... the value is set to the value of
    the version accessor on the parent event" (should be its-version); its:dir is removed only
    "If the element has a version accessor with the value "1.2-basic", "1.2" or greater", but
    test `rdf12-xml-dir-02` (its:dir without rdf:version) expects a plain `"bar"@en`, which needs
    the attribute removed anyway; 3.1: "Features introduced in RDF 1.2 require a version
    announcement" while the annotation tests use no `rdf:version`. Choice: `rdf:version`
    removed and sets the accessor; root version empty; `its:*` always removed, `its:dir` used only
    under 1.2; the version requirement is not enforced. Rating: possible defect in normative text.
15. `rdf:parseType="Triple"`. Quotes (6.2.19): "start-element(IRI := nodeElementIRIs, attributes
    := set()) graph := a new RDF graph) c end-element() Then process the resulting sequence using
    production nodeElement. After processing the node sequence, e.parent.graph MUST be an RDF
    graph containing a single triple." The content is declared `propertyEltList` but Example 22
    has a node element; `IRI := nodeElementIRIs` assigns a set; the single-triple check must be
    on the new graph, not `e.parent.graph` (which holds the enclosing triples). 6.2.35
    `parseOther` excludes "Resource", "Literal", "Collection" but not "Triple" (6.2.21 prose
    includes it). The 6.1 summary allows `idAttr?` and annotations on this element, 6.2.19 does
    not. Test `rdf12-xml-tt-01` ("Ignored triple term", no `rdf:version`) expects an empty graph,
    which neither 6.2.19 (no version condition) nor `parseOther` (an XML literal triple) gives.
    Choice: `ws* nodeElement ws*` content, check on the new graph, "Triple" not `parseOther`,
    6.2.19's attribute list; `tt-01` fails. Rating: possible defect in normative text.
16. Annotation attributes. 6.1 gives `resourcePropertyElt` only `idAttr?` while 6.2.15 adds
    `(annotationAttr | annotationNodeIDAttr)?`; 6.2.20 `parseTypeCollectionPropertyElt` lists only
    `idAttr?, parseCollection` but its prose says "If either the rdf:annotation or
    rdf:annotationNodeID attributes a are given" (tests `an-15`, `an-16` use them). Choice: allowed
    in both. Rating: narrow.
17. RDF/XML small slips. 6.2.22: "If a.IRI == rdf:type then u:=iri(identifier:=i.rdf-term)" (i
    is the rdf:resource or rdf:nodeID attribute; `a` is meant) and "resolve(e, concat("#",
    i.rdf-term))" (string-value meant); 6.2.11 "the following triple is e.parent.graph" (missing
    "added to"); 6.2.27 "rdf-term == bnodeid(rdf-id)" where other productions match
    `string-value`. Choice: the evident intent. Rating: narrow.
18. RDF/XML status and identifiers. Quote (Status): "There have been no substantive changes to
    this document since [rdf-syntax-grammar]", against the change appendix (its:dir,
    parseType="Triple", annotations). 4.2: "Language-tagged strings get the datatype
    rdf:langString" (directional ones get rdf:dirLangString, 5.1.9). Rating: narrow.
19. TriG typos. Quote (TriG 4.4): "\u hex hex hex hex A Unicode code point in the ranges U+0000
    to U+D7FF and U+E000 to U+D7FF" (Turtle 6.4: "U+E000 to U+FFFF"); TriG grammar note 8 says
    "is in the Turtle language". Choice: the Turtle range. Rating: narrow.
20. Case of language tags in RDF/XML outputs. The linked `example09.nt` writes `"That Seventies
    Show"@en-us--ltr` for `xml:lang="en-US"`; RDF/XML does not say to lower-case. Choice: compare
    language tags case-insensitively (RDF 1.2 Concepts). Rating: none.
