# RDF 1.1 N-Triples, N-Quads, Turtle, TriG: Lean translation coverage

## Documents

| Title | Version | URL | Saved file |
|---|---|---|---|
| RDF 1.1 N-Triples | W3C Recommendation, 25 Feb 2014 | https://www.w3.org/TR/n-triples/ | semweb-audit-scratch/full/turtle-family/src/n-triples.html |
| RDF 1.1 N-Quads | W3C Recommendation, 25 Feb 2014 | https://www.w3.org/TR/n-quads/ | .../src/n-quads.html |
| RDF 1.1 Turtle | W3C Recommendation, 25 Feb 2014 | https://www.w3.org/TR/turtle/ | .../src/turtle.html |
| RDF 1.1 TriG | W3C Recommendation, 25 Feb 2014 | https://www.w3.org/TR/trig/ | .../src/trig.html |
| RDF 1.1 Errata (consulted) | wiki page | https://www.w3.org/2001/sw/wiki/RDF1.1_Errata | .../src/errata-rdf11.html |

Lean files: `Owl2Verify/SemWeb/Full/TurtleFamily.lean` (aggregator and cross-checks) and `TurtleFamily/{Base,NTriples,NQuads,Turtle,TriG}.lean`.

## Summary

- 53 rows below (several cover a group of grammar productions): 44 full, 5 simplified, 2 parameter, 2 omitted (security, privacy and non-normative prose).
- 3543 lines of Lean in six files; 121 theorems (kernel evaluation or short proofs), covering every example of the four documents (4 + 3 + 29 + 3, with the printed errors checked as such).
- Only the axioms propext, Classical.choice and Quot.sound occur. No sorry, native_decide, unsafe, partial, opaque.
- Three most important limits:
  1. Relative IRI resolution (RFC 3986 section 5.2) is a parameter; tests use a naive resolver, so IRI results with relative references are only as right as the parameter.
  2. Blank nodes are numbers from a counter, and parsing is bounded by fuel. There is no proof that the parser accepts exactly the grammar's language, nor that the fuel suffices; only examples and some structural lemmas (blank-label reuse, freshness, output well-formedness, escapes) are proved.
  3. The N-Triples/N-Quads line grammar needs a choice (merging adjacent line ends) to accept the documents' own Example 1; other readings are a judgement call (see NT-1).

## Coverage table

Status: full, simplified, parameter, omitted. "NT/NQ/TTL/TG" in a declaration column means the same name in that part's namespace.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| NT 2.2 | grammar [1] ntriplesDoc | NT.NTriplesDoc, pRest, parseDoc | full | |
| NT 2.2 | [2] triple | NT.TripleNode, pTriple | full | |
| NT 2.2 | [3] subject, [4] predicate, [5] object | NT.Subject, Predicate, Object, pSubject, pPredicate, pObject | full | |
| NT 2.2 | [6] literal | NT.Literal, LitSuffix, pLiteral | full | whitespace between string and tag allowed by token grammar |
| NT 2.2 | terminals [144s] LANGTAG .. [10] HEX (13 productions) | NT.LANGTAG, IRIREF, STRING_LITERAL_QUOTE, BLANK_NODE_LABEL, UCHAR, ECHAR, PN_CHARS_*, HEX, EOL | full | each a regular expression; Unicode ranges are the grammar's explicit ranges |
| NT 2.2 | comments, whitespace | NT.skipBlanks, lex | full | EOL merging choice, NT-1 |
| NT 2.3 | absolute IRIs only | Params.isAbsolute | parameter | test: scheme present |
| NT 2.3 | escapes (UCHAR, ECHAR) | unescape, unescapeIri, unescapeString | full | |
| NT 3 | RDF term construction, blank node scope | NT.evalDoc, blankOf, iriOf, literalOf | full | blank nodes numbered |
| NT 3 | language tag as written | NT.lang_case_kept | full | earlier audit RDFMODEL-5 |
| NT 4 | canonical N-Triples | NT.isCanonical, *_canon | full | checked as regexes |
| NT 5, 6 | media type, extension, security | NT.mediaType, fileExtension | simplified | constants only; security text omitted |
| NT 7 | conformance, examples 1-4 | NT.ex1..ex4 | full | all checked |
| NQ 2.2 | [1] nquadsDoc, [2] statement, [6] graphLabel | NQ.pStatement, pRest, GraphLabel, Statement | full | |
| NQ 2.2 | [3]..[5],[7] subject/predicate/object/literal | reuses NT types and recognisers | full | |
| NQ 2.2 | terminals | NQ aliases of NT terminals | full | |
| NQ 3 | dataset construction | NQ.evalQuads, parse (Dataset) | full | |
| NQ 4, 5 | canonical form, media type, security | NQ constants | simplified | |
| NQ 6 | examples 1-3 | NQ.ex1..ex3 | full | |
| TTL 2.2 | [1] turtleDoc, [2] statement | Turtle.Item/Doc, pStatement, pDoc | full | |
| TTL 2.2 | [3] directive, [4] prefixID, [5] base, [5s] sparqlBase, [6s] sparqlPrefix | Turtle.Directive, pStatement | full | |
| TTL 2.2 | [6] triples, [7] predicateObjectList, [8] objectList | pTriples, pPOL, pObjectList | full | |
| TTL 2.2 | [9] verb, [10] subject, [11] predicate, [12] object | pVerb, pSubject, pObject | full | |
| TTL 2.2 | [13] literal, [14] blankNodePropertyList, [15] collection | pLiteral, Obj.bnpl, pCollection | full | |
| TTL 2.2 | [16] NumericLiteral, [128s] RDFLiteral, [133s] BooleanLiteral, [17] String, [135s] iri, [136s] PrefixedName, [137s] BlankNode | Turtle.Literal, pRDFLiteral, pIri, pBlankNode | full | |
| TTL 2.2 | terminals [18]..[168s] (IRIREF, PNAME_NS, PNAME_LN, BLANK_NODE_LABEL, LANGTAG, INTEGER, DECIMAL, DOUBLE, EXPONENT, four string forms, UCHAR, ECHAR, NIL, WS, ANON, PN_CHARS_BASE, PN_CHARS_U, PN_CHARS, PN_PREFIX, PN_LOCAL, PLX, PERCENT, HEX, PN_LOCAL_ESC) | Turtle.IRIREF .. PN_LOCAL_ESC | full | |
| TTL 2.2 | tokenisation (longest match, case-insensitive keywords) | Turtle.lex, candidates, pickLongest | full | `@prefix` vs LANGTAG: keyword wins ties |
| TTL 2.3 | comments | Turtle.skipWs | full | |
| TTL 2.4 | IRIs, relative resolution | Params.resolve, evalIri, iriRef | parameter | RFC 3986 section 5.2 |
| TTL 2.5 | literals, numeric datatypes | evalLiteral | full | prose regex of 2.5.2 differs from grammar, TTL-4 |
| TTL 2.6 | RDF blank nodes | evalBlank, labelNode | full | |
| TTL 2.7 | collections | Turtle.collItems, expandObj | full | |
| TTL 6.4 | escape context table (reserved escapes, numeric, string) | EscapeKind, EscapeContext, escapeAllowed, unescapeIn | full | |
| TTL 7.1 | parser state (baseURI, namespaces, bnodeLabels, curSubject, curPredicate) | Turtle.PState | full | plus counter and output list |
| TTL 7.2 | IRI, prefixed name, blank node, literal constructors | evalIri, lookupNs, evalBlank, evalLiteral | full | TTL-2 wording |
| TTL 7.3 | triple production: subject, verb, objectList, bnpl, collection | evalTriples, expandPOL, expandObj, allocObj | full | TTL-1 wording; emission order as narrated in 7.4 |
| TTL 7.3 | directives | setPrefix, setBase, evalDirective | full | |
| TTL 7.4 | example walkthrough | Turtle.ex27 order theorem | full | |
| TTL 8 | media type, extension | Turtle.mediaType | simplified | |
| TTL 9, 10, 11 | security, privacy, acknowledgements | none | omitted | |
| TTL 1.1 | examples 1-27 (documents' numbering) | Turtle.ex1..ex27 | full | 24 and 26 fail as printed (errata 21, 4) |
| TTL 6.5 | HTML embedding, examples 28, 29 | Turtle.ex28, ex29 | simplified | script content only |
| TG 2.2 | [1g] trigDoc, [2g] block, [3g] wrappedGraph, [4g] triplesOrGraph, [5g] triples2 | TriG.Item, Block, WrappedGraph, TriplesOrGraph, Triples2 | full | |
| TG 2.2 | [6g] labelOrSubject, [7g] graph keyword form | TriG.LabelOrSubject, pBlock | full | |
| TG 2.2 | rules shared with Turtle | TriG.pTriplesBlock, Blank | full | |
| TG 2.2 | terminals | TriG aliases | full | [160s] NIL defined but unused |
| TG 2.3 | dataset, default and named graphs | TriG.parse, Dataset.ofQuads | full | empty named graphs kept |
| TG 3 | parser state with curGraph | TriG.PState (Turtle's plus graphs) | full | spec text "six items" |
| TG 3 | graph handling in 5.3.1 | evalLabel, declareGraph, evalBlock | full | |
| TG 4, 5, 6 | media type, security | TriG constants | simplified | |
| TG | examples 1-3 | TriG.ex1..ex3 | full | Example 3 as printed is not TriG, TG-1 |
| All | Unicode classes beyond ASCII | grammar's explicit ranges, no external table | full | no parameter needed |
| All | non-normative embedding and prose | none | omitted | |

## Validation

- All 4 + 3 + 29 + 3 examples are checked with `decide +kernel`, including expected triples and isomorphism of pairs the documents call equivalent (Turtle 16 and 17, 20 and 21; TriG 2 and 3).
- Printed errors are confirmed as errors: Turtle 24 (undefined prefix, errata 21) and 26 (missing triple, errata 4), TriG 3.
- Cross-checks in `TurtleFamily.lean`: N-Triples examples read as Turtle give the same triples; Turtle examples read as TriG give the same triples in the default graph; `_:a:b` accepted by N-Triples and N-Quads, rejected by Turtle and TriG.
- All four parsers produce `RdfModel.gLang` (earlier audit) for the two language-tag cases.
- Not run: the W3C Turtle test suite. A harness was written but the test files could not be downloaded in time, so no result is claimed. The RFC 3986 resolver used for it passed the 42 examples of RFC 3986 section 5.4 (scratch only, not in the repo).

## Stated claims not proved

- Parser correctness: that the recognisers accept exactly the grammar's language, and that fuel (4 times the tokens plus 8) never runs out on a valid document.
- N-Triples is a subset of Turtle, and Turtle a subset of TriG (checked on examples only).
- The spec's statements that the grammars are LL(1) and that parsing is deterministic.
- That the produced triples are independent of the order of blank node allocation (only isomorphism on examples).

## Observations

- NT-1 (possible new defect). Quote: documents are `triple? (EOL triple)* EOL?` with `EOL ::= [#xD#xA]+`, and comments are treated as white space. A comment line between two triples gives two adjacent EOL tokens, so the documents' own Example 1 is rejected under the literal reading. Choice: a flag that merges adjacent EOLs, with a theorem showing the literal reading rejects Example 1. Not in the earlier audit or errata.
- TG-1 (new editorial defect). TriG Example 3's first comment wraps onto a second uncommented line, so the printed example is not TriG. Choice: a fixed copy is tested.
- TTL-1. Quote: "objectn-1 rdf:rest objectn" and an extra "curSubject rdf:rest rdf:nil" in 7.3. The text uses objects where the list nodes are meant. Choice: the standard B_i chain ending in rdf:nil. Not in earlier audit.
- TTL-2. 7.2 says the key for BLANK_NODE_LABEL is the string matching "PN_LOCAL"; it should be the label. Choice: the label.
- TTL-3. `"A"@base` and `"A"@prefix` are explicitly undefined. Choice: read as language tags.
- TTL-4. The prose regex for double in 2.5.2 lacks `+` in the mantissa sign and requires digits after the dot, unlike grammar [21] (`1.e5`). Choice: grammar. Non-normative prose.
- TTL-5. UCHAR in an IRIREF may decode to forbidden characters, or `\U` to a surrogate or above U+10FFFF; the spec is silent. Choice: no re-check.
- TTL-6. Example 9's displayed IRI contains a literal `&amp;` (HTML double escape); test uses it.
- TTL-7. N-Triples PN_CHARS_U contains `:` and Turtle's does not (errata 30, known).
- TTL-8. Turtle examples 24 and 26 lack a prefix declaration (errata 21) and example 26 lacks a triple (errata 4); both known.
- Other. TriG [160s] NIL unused; the Turtle state is described as five items and TriG's as six; N-Triples section 2 is not marked non-normative, so absolute-IRI-only is a parameter.
- Earlier audit link: the earlier audit listed these grammars as not covered; its RDFMODEL-5 (language tag case) is re-stated as theorems in `TurtleFamily.lean` and the Turtle and N-Triples parts.
