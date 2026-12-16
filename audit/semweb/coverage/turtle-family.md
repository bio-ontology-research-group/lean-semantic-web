# RDF 1.1 N-Triples, N-Quads, Turtle, TriG: Lean translation coverage

## Documents

| Title | Version | URL | Saved file |
|---|---|---|---|
| RDF 1.1 N-Triples | W3C Recommendation, 25 Feb 2014 | https://www.w3.org/TR/n-triples/ | semweb-audit-scratch/full/turtle-family/src/n-triples.html |
| RDF 1.1 N-Quads | W3C Recommendation, 25 Feb 2014 | https://www.w3.org/TR/n-quads/ | .../src/n-quads.html |
| RDF 1.1 Turtle | W3C Recommendation, 25 Feb 2014 | https://www.w3.org/TR/turtle/ | .../src/turtle.html |
| RDF 1.1 TriG | W3C Recommendation, 25 Feb 2014 | https://www.w3.org/TR/trig/ | .../src/trig.html |
| RDF 1.1 Errata (consulted) | wiki page | https://www.w3.org/2001/sw/wiki/RDF1.1_Errata | .../src/errata-rdf11.html |
| RFC 3986 URI Generic Syntax (section 5, delegated by Turtle 6.3 / TriG 4.3) | January 2005 | https://www.rfc-editor.org/rfc/rfc3986.txt | .../complete/src/rfc3986.txt |
| RFC 3629 UTF-8 (delegated by the "always UTF-8" clauses) | November 2003 | https://www.rfc-editor.org/rfc/rfc3629.txt | .../complete/src/rfc3629.txt |
| W3C RDF 1.1 test suites (N-Triples, N-Quads, Turtle, TriG) | rdf-tests, fetched 11 Dec 2026 | https://w3c.github.io/rdf-tests/rdf/rdf11/ | .../complete/tests/{n-triples,n-quads,turtle,trig}/ |

Lean files: `Owl2Verify/SemWeb/Full/TurtleFamily.lean` (aggregator and cross-checks) and `TurtleFamily/{Base,NTriples,NQuads,Turtle,TriG,Rfc3986,Encoding,Html,TestSuite}.lean`.

## Summary

- 69 rows below (several cover a group of grammar productions): 64 full, 0 simplified, 2 parameter, 0 omitted, 3 informative (security considerations, acknowledgements, change logs and references: prose without formal content).
- 4843 lines of Lean in ten files; 163 theorems (kernel evaluation or short proofs), covering every example of the four documents (4 + 3 + 29 + 3, with the printed errors checked as such), all 42 examples of RFC 3986 section 5.4, the four examples of RFC 3629 section 7, and a transcribed sample of 80 W3C test cases.
- The whole W3C RDF 1.1 test suites were run through the Lean parsers (scratch harness, see Validation): N-Triples 68 of 70, N-Quads 85 of 87, Turtle 300 of 313, TriG 343 of 356 pass. Every failure is a case where the printed 1.1 text and the test suite disagree (erratum 30, Observation TTL-5); every evaluation test passes.
- Only the axioms propext, Classical.choice and Quot.sound occur. No sorry, native_decide, unsafe, partial, opaque.
- Three most important limits:
  1. Blank nodes are numbers from a counter, and parsing is bounded by fuel. There is no proof that the parser accepts exactly the grammar's language, nor that the fuel suffices; examples, the test-suite runs and some structural lemmas are the evidence.
  2. "Absolute IRI" (N-Triples and N-Quads 2.2) stays a parameter, tested as "has a scheme"; the full RFC 3987 IRI grammar is not transcribed, so nothing checks that an IRI is a valid IRI beyond the IRIREF production.
  3. The N-Triples/N-Quads line grammar needs a choice (merging adjacent line ends) to accept the documents' own Example 1 (NT-1, known erratum 24); and Appendix A of Turtle (HTML embedding) recognises script elements by their literal start tag only.

## Coverage table

Status: full, simplified, parameter, omitted. "NT/NQ/TTL/TG" in a declaration column means the same name in that part's namespace.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| NT 7 | grammar [1] ntriplesDoc | NT.NTriplesDoc, pRest, parseDoc | full | |
| NT 7 | [2] triple | NT.TripleNode, pTriple | full | |
| NT 7 | [3] subject, [4] predicate, [5] object | NT.Subject, Predicate, Object, pSubject, pPredicate, pObject | full | |
| NT 7 | [6] literal | NT.Literal, LitSuffix, pLiteral | full | whitespace between string and tag allowed by token grammar |
| NT 7 | terminals [144s] LANGTAG .. [162s] HEX (13 productions) | NT.LANGTAG, IRIREF, STRING_LITERAL_QUOTE, BLANK_NODE_LABEL, UCHAR, ECHAR, PN_CHARS_*, HEX, EOL | full | each a regular expression; Unicode ranges are the grammar's explicit ranges |
| NT 7 | comments, whitespace | NT.skipBlanks, lex | full | EOL merging choice, NT-1 |
| NT 2.2 | absolute IRIs only | Params.isAbsolute | parameter | test: scheme present; RFC 3987 absolute-IRI grammar not transcribed |
| NT 2.2, 2.3 | escapes (UCHAR, ECHAR) | unescape, unescapeIri, unescapeString | full | |
| NT 8 | RDF term construction, blank node scope | NT.evalDoc, blankOf, iriOf, literalOf | full | blank nodes numbered |
| NT 8.1 | language tag as written | NT.lang_case_kept | full | earlier audit RDFMODEL-5 |
| NT 4 | canonical N-Triples | NT.isCanonical, *_canon | full | checked as regexes |
| NT 5 | conformance, language IRI | NT.conforms, languageIri | full | |
| NT 6 | media type, content encoding always UTF-8 | NT.mediaType, Utf8.decode, NTriples.parseBytes | full | UTF-8 transcribed from RFC 3629 |
| NT 6.1 | other media types: text/plain "MUST use the escaped form of any character outside US-ASCII", text/turtle | NTriples.conformsTextPlain, escapeNonAscii, NT.otherMediaTypes | full | NT-2 |
| NT 7 | "Unicode code points only in the range U+0 to U+10FFFF" | inUnicodeRange, NTriples.conformsUnicode | full | |
| NT App. B | media type registration (type, subtype, parameters, encoding, magic numbers, extension, Mac type) | NTriples.registration | full | data |
| NT 1-2 | examples 1-4 | NT.ex1..ex4 | full | all checked |
| NQ 4 | [1] nquadsDoc, [2] statement, [6] graphLabel | NQ.pStatement, pRest, GraphLabel, Statement | full | |
| NQ 4 | [3]..[5],[7] subject/predicate/object/literal | reuses NT types and recognisers | full | |
| NQ 4 | terminals | NQ aliases of NT terminals | full | |
| NQ 5 | dataset construction | NQ.evalQuads, parse (Dataset) | full | |
| NQ 3 | Note: no way of serialising empty graphs | nquads_no_empty_named_graph | full | proved for all quad lists |
| NQ 3, 3.1 | conformance, language IRI, media type, UTF-8 | NQ.conforms, languageIri, mediaType, NQuads.parseBytes | full | |
| NQ 3.1.1 | historical text/x-nquads, 7-bit US-ASCII | NQ.historicalMediaType, NQuads.conformsXNQuads | full | |
| NQ 4 | Unicode range | NQuads.conformsUnicode | full | |
| NQ App. B | media type registration | NQuads.registration | full | data |
| NQ 1-2 | examples 1-3 | NQ.ex1..ex3 | full | |
| TTL 6.5 | [1] turtleDoc, [2] statement | Turtle.Statement, TurtleDoc, pStatement, pDoc | full | |
| TTL 6.5 | [3] directive, [4] prefixID, [5] base, [5s] sparqlBase, [6s] sparqlPrefix | Turtle.Directive, pStatement | full | |
| TTL 6.5 | [6] triples, [7] predicateObjectList, [8] objectList | pTriples, pPOL, pObjectList | full | |
| TTL 6.5 | [9] verb, [10] subject, [11] predicate, [12] object | pVerb, pSubject, pObject | full | |
| TTL 6.5 | [13] literal, [14] blankNodePropertyList, [15] collection | pLiteral, Obj.bnpl, pCollection | full | |
| TTL 6.5 | [16] NumericLiteral, [128s] RDFLiteral, [133s] BooleanLiteral, [17] String, [135s] iri, [136s] PrefixedName, [137s] BlankNode | Turtle.Literal, pRDFLiteral, pIri, pBlankNode | full | |
| TTL 6.5 | terminals [18]..[172s] (IRIREF, PNAME_NS, PNAME_LN, BLANK_NODE_LABEL, LANGTAG, INTEGER, DECIMAL, DOUBLE, EXPONENT, four string forms, UCHAR, ECHAR, WS, ANON, PN_CHARS_BASE, PN_CHARS_U, PN_CHARS, PN_PREFIX, PN_LOCAL, PLX, PERCENT, HEX, PN_LOCAL_ESC) | Turtle.IRIREF .. PN_LOCAL_ESC | full | |
| TTL 6.5 | notes: tokenisation (longest match, case-insensitive keywords, no space after sign) | Turtle.lex, candidates, pickLongest | full | `@prefix` vs LANGTAG: keyword wins ties |
| TTL 6 | "Unicode character string encoded in UTF-8"; range U+0000..U+10FFFF | Utf8.decode, Turtle.parseBytes, Turtle.conformsUnicode | full | BOM: TTL-11 |
| TTL 6.1, 6.2 | white space, comments | Turtle.skipWs | full | |
| TTL 6.3 | relative IRI resolution "using only the basic algorithm in section 5.2" of RFC 3986 | Params.resolve, rfc3986Resolve, transformRef, mergePath, removeDots, UriRef.parse, UriRef.toText, rfcParams | full | RFC 3986 5.2.1-5.3 and App. B transcribed; `resolve` stays a field so other resolvers can be plugged in |
| TTL 6.3 | no syntax- or scheme-based normalisation; IRI characters treated as unreserved | rfc3986Resolve | full | the transcription normalises nothing and passes non-ASCII through |
| TTL 6.3 | base URI sources (RFC 3986 5.1.1-5.1.4), "Each @base or BASE directive sets a new In-Scope Base URI, relative to the previous one" | establishBase, Params.initialBase, setBase | full | |
| TTL 6.4 | escape context table (reserved escapes, numeric, string) | EscapeKind, EscapeContext, escapeAllowed, unescapeIn | full | |
| TTL 7.1 | parser state (baseURI, namespaces, bnodeLabels, curSubject, curPredicate) | Turtle.PState | full | plus counter and output list |
| TTL 7.2 | IRI, prefixed name, blank node, literal constructors | evalIri, lookupNs, evalBlank, evalLiteral | full | TTL-2 wording |
| TTL 7.3 | triple production: subject, verb, objectList, bnpl, collection | evalTriples, expandPOL, expandObj, allocObj | full | TTL-1 wording; emission order as narrated in 7.4 |
| TTL 7.1 | directives | setPrefix, setBase, evalDirective | full | |
| TTL 7.4 | example walkthrough | Turtle.ex27_triples | full | |
| TTL 5 | conformance, language IRI | Turtle.conforms, languageIri | full | |
| TTL 5.1 | media type, content encoding, charset parameter | Turtle.mediaType, Turtle.charsetOk51, Turtle.charsetOkB | full | TTL-10 |
| TTL App. B | media type registration (incl. magic numbers, extension, Mac type) | Turtle.registration | full | data; "near the beginning" of the magic numbers is not made precise |
| TTL 4 | Turtle compared to SPARQL (non-normative): case of keywords, `TrUe`, directives anywhere | Turtle.keyword_case, prefix_remap, a_only_verb | full | checks |
| TTL 2-3, 7.4 | examples 1-27 | Turtle.ex1..ex27 | full | 24 and 26 fail as printed (errata 21, 4) |
| TTL App. A | Turtle in HTML script elements, examples 28, 29 | Turtle.ex28, ex29, Html.parseHtmlWith, Html.PlacedInScript, Html.parseHtml_eq_with, Html.scriptBlocks, Html.xhtmlSafe, Html.ex28_html, ex29_html | parameter | Non-normative appendix; the HTML tokenisation that finds the script data blocks is an explicit argument `blocks` of `parseHtmlWith` (HTML5); `scriptBlocks` (literal start tag only) is one instance. Block-wise parsing, base URI, prefix scoping, "placed in a script tag" and the `]]>` escape are translated. |
| TTL App. A.1, A.2 | XHTML CDATA and "]]>" escaping; each data block its own document, prefixes scoped to the block, base of the HTML document | Html.xhtmlSafe, prefix_scoped_to_block, html_base, cdata_escape_typo | full | TTL-9 |
| TG 4.5 | [1g] trigDoc, [2g] block, [3g] triplesOrGraph, [4g] triples2, [5g] wrappedGraph, [6g] triplesBlock | TriG.Item, Block, WrappedGraph, TriplesOrGraph, Triples2, TriplesBlock | full | |
| TG 4.5 | [7g] labelOrSubject, "GRAPH" keyword form | TriG.LabelOrSubject, pBlock | full | |
| TG 4.5 | rules shared with Turtle | TriG.pTriplesBlock, Blank | full | |
| TG 4.5 | terminals | TriG aliases | full | [160s] NIL defined but unused |
| TG 4, 4.1-4.4 | UTF-8, range, white space, comments, IRI references, escapes | TriG.parseBytes, TriG.conformsUnicode, Turtle tokeniser, rfc3986Resolve | full | |
| TG 2.3, 5.3 | dataset, default and named graphs | TriG.parse, Dataset.ofQuads | full | empty named graphs kept |
| TG 5.1 | parser state with curGraph | TriG.PState (Turtle's plus graphs) | full | spec text "six items" |
| TG 5.3.1, 5.3.2 | output graph, triple output | evalLabel, declareGraph, evalBlock | full | |
| TG 3, 3.1 | conformance, language IRI, media type, UTF-8 | TriG.conforms, languageIri, mediaType | full | |
| TG App. B | media type registration | TriG.registration | full | data |
| TG App. A | differences from previous TriG (non-normative): no `=`, no `.` after a graph | trig_appendixA_forms | full | checks |
| TG 2 | examples 1-3 | TriG.ex1..ex3 | full | Example 3 as printed is not TriG, TG-1 |
| All | Unicode classes beyond ASCII | grammar's explicit ranges, no external table | full | no parameter needed |
| NT/NQ/TTL/TG App. B | security considerations (prose) | none | informative | no formal content |
| TTL App. C, D; NT/NQ App. A; TG App. C | acknowledgements, change logs | none | informative | non-normative prose |
| All | references sections | none | informative | Bibliography; no requirement. |

## Validation

- All 4 + 3 + 29 + 3 examples are checked with `decide +kernel`, including expected triples and isomorphism of pairs the documents call equivalent (Turtle 16 and 17, 20 and 21; TriG 2 and 3).
- Printed errors are confirmed as errors: Turtle 24 (undefined prefix, errata 21) and 26 (missing triple, errata 4), TriG 3.
- Cross-checks in `TurtleFamily.lean`: N-Triples examples read as Turtle give the same triples; Turtle examples read as TriG give the same triples in the default graph; `_:a:b` accepted by N-Triples and N-Quads, rejected by Turtle and TriG; Turtle Examples 1 and 9 and TriG Example 2 give the same result with the RFC 3986 resolver as with the naive one (`examples_same_with_rfc3986`).
- All four parsers produce `RdfModel.gLang` (earlier audit) for the two language-tag cases.
- RFC 3986: all 23 normal and 19 abnormal examples of section 5.4 (`normal_examples`, `abnormal_examples`), the non-strict reading of `http:g` (`nonstrict_example`), the two traced runs of remove_dot_segments in 5.2.4 (`removeDots_traces`) and the Appendix B example (`appendixB_example`).
- RFC 3629: the four examples of section 7, decoded and encoded (`rfc3629_examples`); the overlong and surrogate sequences that section 3 names, rejected (`rfc3629_invalid`); round trip at every table boundary (`roundtrip_boundaries`).
- W3C test suites, sample in the repository (`TestSuite.lean`, 80 test cases transcribed literally from the downloaded files): N-Triples 9 positive, 9 negative, plus the 2 bnode-colon tests of TTL-7; N-Quads 3 positive, 4 negative; Turtle 19 evaluation tests (including `IRI-resolution-01`, 41 relative references, and `turtle-subm-27`, nested bases), 9 negative, 5 positive, plus 2 escape tests of TTL-5; TriG 6 evaluation, 6 positive, 6 negative. Each check states the manifest's expected outcome.
- W3C test suites, full run (scratch harness `complete/lean/harness.lean`, output `complete/lean/harness.out`, not in the repository): N-Triples 68/70 (failures: `nt-syntax-bad-bnode-01`, `-02`, erratum 30); N-Triples with the literal grammar (`mergeEol := false`) 67/70 (additionally rejects the positive test `nt-syntax-subm-01`, which has comment lines: NT-1); N-Quads 85/87 (the same two bnode tests); Turtle 300/313 and TriG 343/356 (failures: the 3 `bad-uri-escape` and 10 `bad-numeric-escape` negative tests of each suite, TTL-5). All 145 Turtle and 143 TriG evaluation tests pass (isomorphism checked by a backtracking search in the harness). Base IRI: the URL of the test file.

## Stated claims not proved

- Parser correctness: that the recognisers accept exactly the grammar's language, and that fuel (4 times the tokens plus 8) never runs out on a valid document.
- N-Triples is a subset of Turtle, and Turtle a subset of TriG (checked on examples and on the test suites only).
- The spec's statements that the grammars are LL(1) and that parsing is deterministic.
- That the produced triples are independent of the order of blank node allocation (only isomorphism on examples).
- RFC 3986 5.2.4: that remove_dot_segments terminates within `length + 1` steps (fuel; argued in the doc comment, not proved). RFC 3629: that decoding yields only scalar values and that decode inverts encode for every scalar value (checked at the table boundaries only).

## Observations

- NT-1 (possible new defect). Quote: documents are `triple? (EOL triple)* EOL?` with `EOL ::= [#xD#xA]+`, and comments are treated as white space. A comment line between two triples gives two adjacent EOL tokens, so the documents' own Example 1 is rejected under the literal reading. Choice: a flag that merges adjacent EOLs, with a theorem showing the literal reading rejects Example 1. (The first version said "Not in the earlier audit or errata"; that was wrong.) Correction after review (NSYN-1, KNOWN): this is RDF 1.1 erratum 24 ("Error in the N-Triples Grammar", Patel-Schneider, 2017); RDF 1.2 N-Triples repairs it in prose by allowing blank and comment-only lines anywhere a triple may appear, which is what the merge flag implements. The full test-suite run adds: the literal grammar also rejects the positive W3C test `nt-syntax-subm-01`. Review (2nd round): KNOWN, XRDF-11 (an extra witness for erratum 24, NSYN-1).
- TG-1 (new editorial defect). TriG Example 3's first comment wraps onto a second uncommented line, so the printed example is not TriG. Choice: a fixed copy is tested. Review (NSYN-2): confirmed, typo, not in the errata list.
- TTL-1. Quote: "objectn-1 rdf:rest objectn" and an extra "curSubject rdf:rest rdf:nil" in 7.3. The text uses objects where the list nodes are meant. Choice: the standard B_i chain ending in rdf:nil. Not in earlier audit. Review (NSYN-3): confirmed; the final "curSubject rdf:rest rdf:nil" triple is itself right (curSubject is the last B at that point), only the rdf:rest triples between items name the wrong terms. Same sentence in the RDF 1.2 candidate text.
- TTL-2. 7.2 says the key for BLANK_NODE_LABEL is the string matching "PN_LOCAL"; it should be the label. Choice: the label. Review (NSYN-4): confirmed, editorial; same wording in RDF 1.2.
- TTL-3. `"A"@base` and `"A"@prefix` are explicitly undefined. Choice: read as language tags. Review (NSYN-5): confirmed; the gap is deliberate and stated, and the choice is the grammar's own derivation (LANGTAG); rapper rejects, five other parsers agree with the choice.
- TTL-4. The prose regex for double in 2.5.2 lacks `+` in the mantissa sign and requires digits after the dot, unlike grammar [21] (`1.e5`). Choice: grammar. Non-normative prose. Review (NSYN-6): confirmed; all parsers tested follow the grammar.
- TTL-5. UCHAR in an IRIREF may decode to forbidden characters, or `\U` to a surrogate or above U+10FFFF; the spec is silent. Choice: no re-check. Review (NSYN-7): confirmed; implementations diverge on surrogates. Completion pass: the current W3C RDF 1.1 test suites contain approved negative tests for exactly these cases (`turtle-syntax-bad-uri-escape-01..03`, `turtle-syntax-bad-numeric-escape-01..10`, and the same 13 for TriG), so the test suite has settled what the 1.1 text leaves open; the translation keeps following the text (`escape_tests_accepted_by_text`), and these are the only Turtle and TriG tests it fails. Review (2nd round): KNOWN, XRDF-23 (through NSYN-7; the suite's approved negative tests decide what the 1.1 text leaves open).
- TTL-6. Example 9's displayed IRI contains a literal `&amp;` (HTML double escape); test uses it. Review (NSYN-8): confirmed typo.
- TTL-7. N-Triples PN_CHARS_U contains `:` and Turtle's does not (errata 30, known). Review (NSYN-9): known; the W3C N-Triples tests `nt-syntax-bad-bnode-01/02` contradict the printed grammar. Stated as `bnode_colon_tests_accepted_by_grammar`.
- TTL-8. Turtle examples 24 and 26 lack a prefix declaration (errata 21) and example 26 lacks a triple (errata 4); both known. Review (NSYN-10): known, fixed in RDF 1.2.
- Other. TriG [160s] NIL unused; the Turtle state is described as five items and TriG's as six; N-Triples section 2 is not marked non-normative, so absolute-IRI-only is a parameter. Review (NSYN-11): confirmed typos; all six parsers tested reject relative IRIs in N-Triples (no effect).
- Earlier audit link: the earlier audit listed these grammars as not covered; its RDFMODEL-5 (language tag case) is re-stated as theorems in `TurtleFamily.lean` and the Turtle and N-Triples parts.
- NT-2 (new, minor). Quote (N-Triples 6.1): "N-Triples may also be provided as text/plain. When used in this way N-Triples MUST use the escaped form of any character outside US-ASCII." `BLANK_NODE_LABEL` admits non-ASCII characters (PN_CHARS_BASE) but no UCHAR, so a label such as `_:é` has no escaped form; the document cannot be sent as text/plain unless the writer renames the blank node (which keeps the graph). Choice: text/plain conformance is "ASCII only and N-Triples" (`conformsTextPlain`); `text_plain_blank_label_impossible` shows that escaping such a document leaves the language. Not in the errata or the earlier audit as far as checked. Review (2nd round): CONFIRMED-NARROW, XRDF-13 (satisfiable for every graph by relabelling; same sentence in the RDF 1.2 draft; `text_plain_blank_label_impossible` judged faithful).
- NT-3 (new, editorial). The N-Triples and N-Quads media type registrations say the hexadecimal digits of `\uXXXX` are `[0-9A-F]`; the grammar's HEX (and the Turtle and TriG registrations) also allow `[a-f]`. Choice: the grammar. Review (2nd round): KNOWN, XRDF-14 (w3c/rdf-n-triples PR 122, merged 22 Nov 2026; the RDF 1.2 drafts say `[0-9A-Fa-f]`).
- NQ-1 (new, editorial). N-Quads 5.1 says a literal has "a datatype IRI of iri", but N-Quads has no `iri` production (the datatype is an IRIREF), and 3 says a conforming parser "makes the serialized RDF graph ... available" where a dataset is meant. Choice: IRIREF; dataset. Review (2nd round): CONFIRMED-NARROW (editorial), XRDF-15 ("graph" fixed in the RDF 1.2 N-Quads draft, "of iri" still there).
- TTL-9 (new, editorial). Quote (Turtle A.1, non-normative): "If the character sequence "]]>" occurs in the document it must be escaped using strings escapes (]T>)." U+0054 is `T`, so the printed escape spells "]T>"; the escape of "]]>" is `]]>`. Also these are numeric escapes, not string escapes in the terms of 6.4, and they are only usable inside IRIs and strings. Choice: `cdata_escape_typo` checks both escapes. Confirmed in the saved HTML source. Review (2nd round): KNOWN (typo), XRDF-16 (w3c/rdf-turtle#129, fixed in the RDF 1.2 Turtle draft).
- TTL-10 (new, minor). Turtle 5.1: "Charset parameters on the mime type are required until such time as the text/ media type tree permits UTF-8 to be sent without a charset parameter"; Appendix B: "charset — this parameter is required when transferring non-ASCII data." For ASCII content without a charset the two disagree. Choice: both stated as predicates (`charsetOk51`, `charsetOkB`) and compared in `charset_rules_differ`. Review (2nd round): KNOWN, XRDF-17 (w3c/rdf-turtle#146; the RDF 1.2 Turtle draft drops the charset wording).
- TTL-11 (new, gap). None of the four documents mentions a byte order mark. The documents delegate decoding to RFC 3629, whose section 6 allows two treatments of an initial U+FEFF: as a character ("U+FEFF in the first position of a stream MAY be interpreted as a zero-width non-breaking space"), which is not white space in any of the grammars, so the document is not in the language; or as a signature that "may be stripped before processing the text". RFC 3629 asks protocols that are always UTF-8 to forbid the signature ("A protocol SHOULD forbid use of U+FEFF as a signature ..."); none of the four documents does. Both readings are translated: `bom_not_whitespace` (character: rejected) and `bom_signature_reading` with `Utf8.stripSignature` (signature: the same bytes give the triple). The parsers (`parseBytes`) follow the character reading. (Corrected in the second pass: the first version called the character reading "the grammar" and said implementations were not checked.) Review (2nd round): CONFIRMED-NORMATIVE, XRDF-19 (parsers split along the two readings: Jena, RDF4J, N3.js accept; rdflib for N-Triples, pyoxigraph, rapper reject; user reports in Comunica, rdflib, N3.js; still silent in the RDF 1.2 drafts).

## Completion pass (December 2026)

Corrections from the review (`audit/semweb/newdefects/rdf-syntax.md`):
- NT-1 claimed "Not in the earlier audit or errata"; it is RDF 1.1 erratum 24 (review NSYN-1, KNOWN). Corrected in the observation and in the doc comments of `NTriples.lex`/`lexAux` and `ex1_literal_reading_rejects`. The Lean statement itself was judged faithful by the review and is unchanged.
- TTL-1 wording: the "curSubject rdf:rest rdf:nil" triple is not wrong; noted in the observation.
- Review verdicts added to every observation of this module. No observation of this module was refuted (the two refuted items of the group, NSYN-12 and NSYN-20, belong to RDFC-1.0), so no Lean statement had to be re-worded for a refutation.
- Table corrections: section numbers were wrong in several rows (the N-Triples grammar is section 7, not 2.2; N-Quads has no canonical form and its grammar is section 4; Turtle has no sections 8 to 11; TriG's grammar is 4.5); fixed.

Rows moved to full:
- TTL 2.4/6.3 relative IRI resolution: parameter -> full. RFC 3986 section 5 transcribed (`Rfc3986.lean`: Appendix B split, 5.1 base precedence, 5.2.2 strict and non-strict transform, 5.2.3 merge, 5.2.4 remove_dot_segments, 5.3 recomposition), checked on all 42 RFC examples, the two traces, and the W3C `IRI-resolution-01` test. `Params.resolve` stays a field (kept name) with `rfcParams` as the instance.
- NT 5/6, NQ media type rows, TTL 8, TG 4-6 (all "simplified, constants only"): split into the content-encoding rows (UTF-8 from RFC 3629, `Encoding.lean`), the other-media-type rows (N-Triples text/plain, N-Quads text/x-nquads), the Turtle charset rules, and the four registration forms as data; all full. Their security prose moved to the single "omitted" security row.
- TTL 6.5 "HTML embedding, examples 28, 29": the formal content of Appendix A.1 and A.2 is now translated (`Html.lean`: data blocks, one document per block, prefix scoping, HTML base, XHTML "]]>" rule) and full; the row for finding script elements stays simplified (literal start tag).

Counts: before 53 rows (44 full, 5 simplified, 2 parameter, 2 omitted), 3543 lines, 121 theorems; after 69 rows (64 full, 1 simplified, 1 parameter, 3 omitted), 4799 lines, 160 theorems.

Rows added: NT 6.1 text/plain; NT 7 Unicode range; NT App. B; NQ 3 Note on empty graphs (proved for all quad lists); NQ 3.1.1; NQ 4 range; NQ App. B; TTL 6 UTF-8 and range; TTL 6.3 no normalisation; TTL 6.3 base sources; TTL 5 conformance; TTL 5.1 charset; TTL App. B; TTL 4 (non-normative comparison with SPARQL, existing checks); TTL App. A.1/A.2; TG 4 encoding etc.; TG 3; TG App. B; TG App. A; references.

Validation added: `TestSuite.lean` (80 transcribed W3C tests) and the full test-suite run with its results above (the earlier pass could not download the suite); RFC 3986 and RFC 3629 examples; `examples_same_with_rfc3986`; `nquads_no_empty_named_graph`.

New observations: NT-2, NT-3, NQ-1, TTL-9, TTL-10, TTL-11 (appended; earlier numbers unchanged).

What remains not full, and why:
- NT 2.2 absolute IRIs only: parameter. Deciding "absolute IRI" needs the RFC 3987 IRI grammar (with its Unicode ranges); out of scope for this document set. Tested as "has a scheme".
- TTL App. A script element recognition: simplified. Finding script elements and their type attribute is HTML5 tokenisation, another specification; the literal start tag of the examples is recognised.
- Security considerations, acknowledgements, change logs, references: omitted, prose without formal content.

## Second correction pass (December 2026)

Review report `audit/semweb/newdefects/ext-rdf.md` (XRDF-n); XRDF-11, 13 to 17, 19 and 23 concern this module.

Corrections:
- XRDF-19 (TTL-11, CONFIRMED-NORMATIVE): the review shows that RFC 3629, to which the documents delegate
  decoding, admits two readings of an initial byte order mark, and that the Lean theorem covered only one.
  The observation no longer calls the character reading "the grammar"; the doc comment of `bom_not_whitespace`
  (Encoding part) now names it the character reading; the signature reading is new: `Utf8.stripSignature` and
  `bom_signature_reading` (the BOM-prefixed bytes give the triple in Turtle and N-Triples once the signature is
  stripped). `bom_not_whitespace` keeps its name and statement (it is still what the name says).
- Review status added to NT-1 (KNOWN, XRDF-11), TTL-5 (KNOWN, XRDF-23), NT-2 (CONFIRMED-NARROW, XRDF-13),
  NT-3 (KNOWN, XRDF-14), NQ-1 (CONFIRMED-NARROW, XRDF-15), TTL-9 (KNOWN, XRDF-16), TTL-10 (KNOWN, XRDF-17),
  TTL-11 (CONFIRMED-NORMATIVE, XRDF-19). The review judged the other Lean statements faithful; no other change.

Reviewer claims not followed: none. (The review's side finding that rdflib and RDF4J reject the valid line
`_:é <http://ex.org/p> "x" .` concerns implementations; the Lean N-Triples parser accepts it, as
`text_plain_blank_label_impossible` already states.)

Rows moved to full: none. The one simplified row (finding HTML script elements, which is HTML5 tokenisation)
and the one parameter row (absolute IRIs in N-Triples/N-Quads, which needs the RFC 3987 grammar with its
Unicode ranges) keep their reasons; the three omitted rows are prose without formal content.

Counts: rows unchanged (69: 64 full, 1 simplified, 1 parameter, 3 omitted); Lean 4799 to 4824 lines, 160 to 161
theorems.

Compile: every file of the module recompiled in dependency order (Base, NTriples, NQuads, Turtle, TriG,
Rfc3986, Encoding, Html, TestSuite to `.olean`, then `TurtleFamily.lean`), zero errors.
