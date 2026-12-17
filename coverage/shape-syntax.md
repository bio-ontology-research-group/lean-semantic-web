# ShapeMap Structure and Language, and SHACL Compact Syntax: Lean translation coverage

## Documents

- ShapeMap Structure and Language, Draft Community Group Report 13 July 2017, Shape Expressions Community Group (editors Prud'hommeaux, Baker). Not a W3C Standard; the status section calls it "an initial editor's proposal to the CG". URL http://shex.io/shape-map/ (this version http://shex.io/shape-map-20170713). Saved: `$DATA/semweb-audit-scratch/full/shape-syntax/src/shape-map.html` (text `shape-map.txt`). This 2017 report is what is translated.
- For comparison only: the current editor's draft, https://shexspec.github.io/shape-map/, saved as `src/shape-map-ed.html` (`shape-map-ed.txt`). It renames nodeSelector/shapeLabel to node/shape, allows blank-node subjects, puts `a` in the predicate position, defines "triplesMatches" and says the fixed ShapeMap is a set. Its grammar changes are available as `Dialect.editorsDraft`; nothing else of it is translated.
- SHACL Compact Syntax, SHACL Community Group draft (respec status CG-DRAFT, publishDate 9 January 2018; editors Knublauch, Alexiev). Not a W3C Standard. URL https://w3c.github.io/shacl/shacl-compact-syntax/. Saved: `src/shacl-compact-syntax.html` (text `shacl-compact-syntax.txt`). No errata page exists. The test cases it links are non-normative and were not fetched.
- ShEx 2.1 ShExJ / ShExR (task item 3): already translated in `LeanSemanticWeb/Specs/Shex/ShExJ.lean` and `ShExR*.lean` (coverage `shex.md`); the one part left out there, reading ShExJ as JSON-LD, was not reached here either.
- Lean files: `LeanSemanticWeb/Specs/ShapeSyntax.lean` (umbrella) and `LeanSemanticWeb/Specs/ShapeSyntax/{Lex,ShapeMap,ShapeMapGrammar,ShapeMapExamples,ShaclcSyntax,ShaclcTranslate,ShaclcExamples,ShaclcChecks,Gap}.lean`, namespace `LeanSemanticWeb.Specs.ShapeSyntax`. No other `LeanSemanticWeb` module is imported; the RDF term model and the Turtle/SPARQL terminal scanners are written locally (`Lex`), in the style of, but not copied from, `Shex/ShExCLex.lean`. There is no earlier fragment module or audit report for either document, so every observation below is new.

## Summary

- Inventory: 147 rows: 130 full, 2 simplified, 5 parameter, 0 omitted, 10 informative. ShapeMap (2017 report) 64 rows, SHACL Compact Syntax 82 rows, ShExJ/ShExR (task item 3) 1 row. The two rows still `simplified` are the JSON form of ShapeMaps (the report shows it only by example) and Sec. 4's printed rule for P's object, which contradicts itself (Observation 4).
- Lean: 3035 lines in 10 files; 75 theorems and 9 `example`s. Of these, 65 (56 theorems and the 9 examples) are checks evaluated by `decide` / `decide +kernel` (every example of both documents, one or more checks per production rule, grammar rejections); the others are general proofs: `resolve_isFixed` (Sec. 4 output is a fixed ShapeMap), `resolveSet_noDup`, `parse_query` (every parsed ShapeMap is a query ShapeMap), `fixed_isQuery`, `fixed_isResult`, `translate_preds` / `toRdf_preds` / `no_sh_and` (the "subset of SHACL Core" limit for every SHACLC text and every choice of parameters), `Pred.mem_all`, `NodeParam.mem_all`, `PropertyParam.mem_all`, `dflt_WF`, `appInfo_absent_ok`, `printed_rule_inconsistent` (the printed Sec. 4 rule for P's object contradicts itself). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`; the main theorems depend at most on `propext`, `Classical.choice`, `Quot.sound`.
- How it is organised. Both grammars are transcribed production by production as abstract-syntax types and a total recursive-descent parser over a token list; the terminals they share with Turtle and SPARQL are scanners in `Lex`. ShapeMap's structure, validity conditions and the resolution of query ShapeMaps against a graph are executable functions with proofs of their basic properties. Every SHACLC production rule is one Lean function producing triples; the predicate of every produced triple is drawn from a closed enumeration, which turns the document's "subset of SHACL Core" into a theorem. The document's Person example is checked to give a graph isomorphic to its Turtle (isomorphism by an explicit blank-node bijection).
- The three most important limits, in plain words: (1) for SHACLC, three things the rules leave open are parameters: relative-IRI resolution, the list of "RDF datatypes supported by SPARQL 1.1" (which decides between sh:datatype and sh:class), and what an "ill-formed node" is; the checks use one simple choice of each. (2) The ShapeMap report is translated as printed: its own Example 3 does not parse under its grammar and its JSON example is not JSON, so these examples are checked against the editor's-draft grammar and against a quote-corrected JSON text; the JSON form of ShapeMaps is read off Example 1 only, since the report does not define it. (3) Nothing is checked against an external test suite (the SHACLC test files were not fetched, and the ShapeMap report has none of its own), and that the parsers accept exactly the printed languages, and that the fuel never runs out, is argued rather than proved.

## Coverage table

### ShapeMap Structure and Language (13 July 2017)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, Status | introduction, status | - | informative | no formal content |
| 1 | ShapeExpression: "a Boolean expression of ShEx shapes" | - | informative | Terminology: "a Boolean expression of ShEx shapes"; the label is all that the ShapeMap uses. ShapeExpression is defined by ShEx 2 (`Full/Shex`). |
| 1 | focus node | `Term` (as node selector), `SubjPat.focus`, `ObjPat.focus` | full | |
| 1 | Node: IRI, blank node, Literal | `Term` | full | RDF 1.1 terms |
| 1 | Graph: a set of triples | `Triple`, `Graph` | full | list read as a set |
| 2 | non-normative parts, RFC 2119 | - | informative | editorial |
| 2 | document compliance: conforms to the grammar and gives a valid ShapeMap structure | `complies` | full | |
| 3 | ShapeMap: a set of shape associations | `ShapeMapT` | full | |
| 3 | shape association members nodeSelector, shapeLabel; optional status, reason, appInfo | `ShapeAssociation` | full | |
| 3 | nodeSelector: RDF node or triple pattern | `NodeSelector` | full | |
| 3 | shapeLabel: shapeExprLabel or "START" | `ShapeLabel` | full | blank-node labels representable, not writable in the grammar (Observation 10) |
| 3 | status: "nonconformant" or "conformant", default conformant | `Status`, `ShapeAssociation.effectiveStatus` | full | |
| 3 | reason: optional string | `ShapeAssociation.reason` | full | |
| 3 | appInfo: application-specific JSON-LD structure | `Json`, `ShapeAssociation.appInfo`, `ShapeAssociation.appInfoOk`, `ShapeMapT.appInfoOk` | parameter | What "an application-specific JSON-LD structure" is belongs to JSON-LD: `appInfoOk` takes the JSON-LD test as the argument `isJsonLd`; the value itself is any JSON value. |
| 3 | '.' member access | structure projections | full | |
| 3 | triple pattern: subject pattern, predicate IRI, object pattern | `TriplePattern`, `SubjPat`, `ObjPat` | full | |
| 3 | subject pattern: IRI, focus selector or wildcard | `TriplePattern.wf` | full | |
| 3 | object pattern: IRI, literal, focus selector or wildcard | `TriplePattern.wf` | full | |
| 3 | focus selector, wildcard | `SubjPat.focus/.wildcard`, `ObjPat.focus/.wildcard` | full | |
| 3 | "A triple pattern has exactly one focus selector" | `TriplePattern.wf`; `tp_two_foci`, `tp_no_focus` | full | |
| 3 | maps to a SPARQL triple pattern: V fresh variable or focus token; focus in subject or object; predicate an IRI | `SPos`, `SparqlTP`, `SparqlTP.matches`, `toSparql` | full | SPARQL matching restricted to one triple pattern |
| 3 | query ShapeMap | `isQuery` | full | |
| 3 | fixed ShapeMap; validation takes a fixed ShapeMap | `isFixed`, `fixed_isQuery` | full | the validation itself is ShEx 2 (`Full/Shex`), not repeated |
| 3 | result ShapeMap | `isResult`, `fixed_isResult` | full | |
| 3 | "No two shape associations ... same combination of nodeSelector and shapeLabel" | `noDupPairs`, `valid` | full | |
| 3 | Example 1 (two invalid JSON ShapeMaps) | `ex1a_verbatim_not_json`, `ex1b_verbatim_not_json`, `ex1a_invalid`, `ex1a_statuses`, `ex1b_invalid`, `ex1_single_valid` | full | printed JSON is malformed (Observation 1) |
| 4 | usage as goal or result | - | informative | informative |
| 4 | query ShapeMap + graph -> fixed ShapeMap | `resolve`, `resolveSet`, `resolve_isFixed`, `resolveSet_noDup` | full | duplicates: Observation 6 |
| 4 | node selector that is an RDF node is kept | `resolveOne` | full | |
| 4 | P: subject fresh variable if focus or wildcard, else A's subject | `toSparql` | full | |
| 4 | P's predicate is A's predicate | `toSparql` | full | |
| 4 | P: object fresh variable if focus or wildcard, "otherwise P's subject is A's object" | `toSparql`, `printed_rule_inconsistent` | simplified | As printed the clause makes P's subject equal both A's subject (or a fresh variable) and A's object; `printed_rule_inconsistent` proves the printed text contradicts itself, so the intended reading "P's object is A's object" is translated (Observation 4). |
| 4 | for each matching triple T, F with A's shapeLabel and T's subject / object as nodeSelector | `selectFoci`, `resolveOne`; `ex3_resolved`, `resolve_fixed_subject` | full | |
| 5 | Example 2 (simple fixed ShapeMap) | `ex2_verbatim_rejected`, `ex2_fixed`, `ex2_isFixed` | full | trailing comma (Observation 3) |
| 5 | result ShapeMap "could include a status=\"conformant\"" | - | informative | "could include a status=\"conformant\"": a permission; the grammar of Sec. 6 has no syntax for status (Observation 9). |
| 5 | Example 3 (query ShapeMap with four associations) | `ex3_rejected_2017`, `ex3_editorsDraft`, `ex3_query_not_fixed`, `ex3_line4_2017` | full | not derivable in the 2017 grammar (Observation 2) |
| 5 | nodeSelector before '@', shapeLabel after '@', FOCUS, '_', 'a' = rdf:type | `pShapeAssociation`, `pTriplePattern`, `rdfType` | full | |
| 6 | [1] shapeMap | `pShapeMap`, `parse` | full | |
| 6 | [2] shapeAssociation | `pShapeAssociation` | full | |
| 6 | [3] nodeSelector | `pNodeSelector` | full | |
| 6 | [4] subjectTerm ::= iri / 'a' | `pSubjectTerm`; `ex3_a_subject_2017` | full | |
| 6 | [5] objectTerm | `pObjectTerm` | full | |
| 6 | [6] triplePattern | `pTriplePattern`, `pPredicate` | full | |
| 6 | [7] shapeLabel | `pShapeLabel` | full | |
| 6 | [13t] literal, [16t] numericLiteral | `pLiteral`; `literal_forms` | full | Turtle datatypes |
| 6 | [65x] rdfLiteral, [66x] langString | `pLiteral` | full | |
| 6 | [134s] booleanLiteral | `pLiteral` | full | |
| 6 | [135s] string | `pLiteral`, `scanString` | full | |
| 6 | [136s] iri ::= IRIREF | `pIri` | full | taken as written; no base or prefixes in this grammar |
| 6 | "longest matching terminal"; PASSED TOKENS between terminals | `lexOne`, `lexAux`, `skipWs` | full | |
| 6 | [18t] IRIREF | `scanIriBody` | full | |
| 6 | [142s] BLANK_NODE_LABEL | `scanBlankLabel`, `Tok.blank` | full | unused by the 2017 productions (Observation 5) |
| 6 | [17] AT_START, precedence over LANGTAG | `lexOne`; `atStart_token` | full | |
| 6 | [145s] LANGTAG | `scanLangtag` | full | |
| 6 | [19t] INTEGER, [20t] DECIMAL, [21t] DOUBLE, [155s] EXPONENT | `scanNumber`, `scanExponent` | full | |
| 6 | [156s]-[159s] string terminals | `scanShortStr`, `scanLongStr`, `scanString` | full | |
| 6 | [73x]-[76x] language-tagged string terminals | `lexOne` (string + LANGTAG, no space) | full | `chat_atStart` (Observation 7) |
| 6 | [26t] UCHAR, [160s] ECHAR | `scanUchar`, `scanEchar` | full | surrogate code points rejected |
| 6 | [164s] PN_CHARS_BASE, [165s] PN_CHARS_U, [167s] PN_CHARS | `isPnCharsBase`, `isPnCharsU`, `isPnChars` | full | |
| 6 | [168s] PN_PREFIX, [169s] PN_LOCAL, [170s] PLX, [171s] PERCENT, [172s] HEX, [173s] PN_LOCAL_ESC | `scanPnPrefix`, `scanPnLocal`, `scanPlx`, `isHex` | full | defined but unreachable from the 2017 productions (Observation 5); used by the SHACLC lexer |
| 3 (Ex. 1) | JSON form of ShapeMaps | `parseJson`, `ofJson`, `assocOfJson`, `parseJsonShapeMap` | simplified | the document shows it only by example; member names from Example 1, node selector strings read with [3], unknown members rejected |
| A | references | - | informative | References. |
| ED | editor's-draft grammar ([4] with BLANK_NODE_LABEL, predicate ::= iri / RDF_TYPE) | `Dialect.editorsDraft` | full | comparison only |
| ED | fixed ShapeMap is a set (duplicates once) | `resolveSet`, `dedup`, `resolveSet_noDup` | full | comparison only |

### SHACL Compact Syntax (CG draft, 9 January 2018)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract | "the Compact Syntax for a subset of SHACL Core" | `Pred`, `predIris`, `translate_preds`, `toRdf_preds`, `no_sh_and`, `not_expressible`, `expressible_sample` | full | the subset is the closed predicate set the rules can produce |
| 1.1 | prefix bindings rdf, rdfs, sh, xsd, ex | `rdfNs`, `rdfsNs`, `shNs`, `xsd`, `ex` | full | |
| 1.2 | extended Person example and its Turtle graph | `personText`, `personExpected`, `person_valid`, `person_iso` | full | isomorphism by an explicit blank-node bijection |
| 1.2 | `shapeClass` snippet: `a sh:NodeShape, rdfs:Class`, no sh:targetClass | `shapeClass_snippet` | full | body left empty (the snippet's "...") |
| 1.2 | recommended file ending .shaclc | `shaclcMediaType`, `recommended_ending_registered` | full | |
| 2 | validity: parseable, no errors in the rules, no ill-formed nodes | `isValidDoc`, `toRdf`, `noIllFormed` | full | ill-formedness is a parameter |
| 2 | shaclDoc | `ShaclDoc`, `parseTokens`, `parse`; `directive_after_shape` | full | |
| 2 | directive, baseDecl, importsDecl, prefixDecl | `Directive`, `pDirective`, `pDirectives` | full | |
| 2 | nodeShape, targetClass | `ShapeDecl.nodeShape`, `pShapeDecl`, `pIriPlus`; `target_plus` | full | |
| 2 | shapeClass | `ShapeDecl.shapeClass`, `pShapeDecl` | full | |
| 2 | nodeShapeBody | `pBody`, `pConstraints` | full | |
| 2 | constraint | `Constraint`, `pConstraint`, `startsNodeOr` | full | |
| 2 | nodeOr, nodeNot, nodeValue, negation | `NodeOr`, `NodeNot`, `pNodeOr`, `pNodeNot`, `pNodeNotMore`, `pNodeOrs` | full | |
| 2 | propertyShape | `Constraint.property`, `pConstraint`, `pItems` | full | |
| 2 | propertyOr, propertyNot | `PropItem.or`, `PropNot`, `pPropOr`, `pPropNot`, `pPropNotMore` | full | |
| 2 | propertyAtom | `PropAtom`, `pAtom` | full | |
| 2 | propertyCount, propertyMinCount, propertyMaxCount | `PropItem.count`, `pCount` | full | lexical forms kept |
| 2 | propertyType | `PropAtom.type` | full | |
| 2 | nodeKind (six keywords) | `NodeKindKw`, `nodeKindOf` | full | |
| 2 | shapeRef | `PropAtom.shapeRef` | full | |
| 2 | propertyValue | `PropAtom.value` | full | |
| 2 | path, pathAlternative | `Path`, `pPath`, `pSeqMore` | full | |
| 2 | pathSequence | `PathSeq`, `pSeq`, `pEltMore` | full | |
| 2 | pathElt, pathEltOrInverse, pathInverse, pathMod | `PathElt`, `PathMod`, `pElt`, `pMod` | full | |
| 2 | pathPrimary | `PathPrimary`, `pPrimary` | full | |
| 2 | iriOrLiteralOrArray, array | `Value`, `pValue`, `pIriOrLitStar` | full | |
| 2 | iriOrLiteral | `IriOrLit`, `pIriOrLit` | full | |
| 2 | iri, prefixedName | `Iri`, `pIri` | full | |
| 2 | literal, booleanLiteral, numericLiteral, rdfLiteral, datatype, string | `Lit`, `pLiteral` | full | |
| 2 | nodeParam (24 names) | `NodeParam`, `NodeParam.name`, `NodeParam.mem_all`; `targetClass_not_param` | full | |
| 2 | propertyParam (28 names) | `PropertyParam`, `PropertyParam.name`, `PropertyParam.mem_all`; `lessThan_node_rejected` | full | |
| 2 | KW_BASE ... KW_FALSE, implicit literal tokens | `Tok.word`, `Tok.punct`, `wordList`, `lexOne`; `keyword_case` | full | case-sensitive |
| 2 | PASS, COMMENT | `skipWs` | full | |
| 2 | IRIREF (excludes `=`) | `scanIriBody true` | full | Observation 15 |
| 2 | PNAME_NS, PNAME_LN | `scanPname` | full | |
| 2 | ATPNAME_NS, ATPNAME_LN | `lexOne` (`@` case) | full | |
| 2 | LANGTAG | `scanLangtag` | full | |
| 2 | INTEGER, DECIMAL, DOUBLE, EXPONENT | `scanNumber` | full | |
| 2 | STRING_LITERAL1/2, STRING_LITERAL_LONG1/2 | `scanString` | full | |
| 2 | UCHAR, ECHAR, HEX | `scanUchar`, `scanEchar`, `isHex` | full | |
| 2 | fragment WS | - | full | unused by any rule; PASS is the same set |
| 2 | PN_CHARS_BASE (without astral planes), PN_CHARS_U, PN_CHARS, PN_PREFIX, PN_LOCAL, PLX, PERCENT, PN_LOCAL_ESC | `isPnCharsBase false`, `scanPnPrefix false`, `scanPnLocal false`, `scanPlx` | full | Observation 18 |
| 2 | parser input: text plus optional base URI (initial ?baseURI) | `Params.initialBase` | parameter | |
| 2 | initial prefix mapping rdf, rdfs, sh, xsd | `initialPrefixes`; `initial_prefixes` | full | |
| 2 | output: a new RDF graph | `translate`, `toRdf` | full | |
| 2 | rule baseDecl | `trDirective`; `base_relative` | full | |
| 2 | rule importsDecl (a set) | `trDirective` | full | duplicates kept once |
| 2 | rule prefixDecl | `trDirective`; `prefix_redeclared` | full | |
| 2 | final `?baseURI rdf:type owl:Ontology` | `trOntology`; `person_iso`, `imports_initial_base` | full | Observation 13 |
| 2 | error if imports but no base | `trOntology`; `imports_without_base` | full | |
| 2 | `?baseURI owl:imports ?iri` for each import | `trOntology` | full | |
| 2 | rule nodeShape | `trShapeDecl` | full | |
| 2 | rule shapeClass | `trShapeDecl`; `shapeClass_snippet` | full | |
| 2 | rule targetClass | `trTargets`; `initial_prefixes` | full | |
| 2 | rule nodeShapeBody | `trBody` | full | |
| 2 | rule constraint | `trConstraint` | full | |
| 2 | rule nodeOr | `trNodeOr`, `trNodeNotsFresh`; `nodeOr_two` | full | |
| 2 | rule nodeNot | `trNodeNot`; `nodeNot_and_array` | full | |
| 2 | rule nodeValue | `trNodeValue`; `nodeNot_and_array` | full | |
| 2 | rule propertyShape | `trConstraint` | full | |
| 2 | rule propertyCount | `trCount`; `counts` | full | Observation 11 |
| 2 | rule propertyOr | `trItem`, `trPropNotsFresh`; `property_atoms`, `person_iso` | full | |
| 2 | rule propertyNot | `trPropNot`; `property_atoms` | full | |
| 2 | rule propertyAtom (nested body -> sh:node) | `trAtom`; `person_iso` | full | Observation 19 |
| 2 | rule propertyType (sh:datatype if a SPARQL 1.1 datatype, else sh:class) | `trPropertyType`, `Params.isSparqlDatatype`, `sparqlDatatypes`; `propertyType_split` | parameter | the list is not given (Observation 12) |
| 2 | rule nodeKind | `trNodeKind` | full | |
| 2 | rule shapeRef | `trShapeRef`; `property_atoms` | full | |
| 2 | rule propertyValue | `trPropertyValue`; `property_atoms` | full | |
| 2 | rule path | `trPath`, `trSeqs`; `paths` | full | |
| 2 | rule pathSequence | `trSeq`, `trElts`; `paths` | full | |
| 2 | rule pathEltOrInverse | `trElt`; `paths` | full | |
| 2 | rule pathElt (?, +, *) | `trElt`, `PathMod.pred`; `paths` | full | |
| 2 | rule pathPrimary | `trPrimary`; `paths` | full | |
| 2 | rule iriOrLiteralOrArray (RDF list) | `iriOrLiteralOrArray`, `mkList`; `empty_array` | full | |
| 2 | rule iriOrLiteral ("Turtle's parsing rules") | `iriOrLiteral`; `literals` | full | Turtle 7.2 datatypes; no lexical normalisation, as Turtle |
| 2 | rule iri (error if no matching prefix) | `iri`; `missing_prefix` | full | |
| 2 | rule IRIREF (relative IRIs resolved against ?baseURI) | `iriRef`, `Params.resolve`, `Params.WF`, `dflt_WF` | parameter | RFC 3986 resolution delegated |
| 2 | "produce no ill-formed nodes" | `Params.wellFormed`, `noIllFormed` | parameter | not defined by the document |
| 2 | Test Cases (non-normative; isomorphic graphs) | `Iso`, `IsoUnder`, `tableMap` | informative | The section is headed non-normative; it only links test files. `Iso` is a graph isomorphism used for the Person example. |
| IANA | text/shaclc registration fields | `MediaTypeReg`, `shaclcMediaType` | full | data |
| IANA | security, interoperability, applications, contact | - | informative | prose |
| Ack | acknowledgements | - | informative | Acknowledgements. |

### ShEx 2.1 ShExJ / ShExR (task item 3)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| ShEx 2.1 Sec. 4, App. A, App. B | ShExJ reading, ShExR schema | (in `Full/Shex`, not here) | informative | The saved texts of these two documents contain no ShExJ or ShExR text (task item 3, not a row of either document); ShExJ and ShExR are covered by `shex.md`. |

## Validation

- ShapeMap Example 1 (both JSON texts): `ex1a_verbatim_not_json`, `ex1b_verbatim_not_json` (as printed, not JSON); with quotes supplied `ex1a_invalid`, `ex1a_statuses`, `ex1b_invalid`; the de-duplicated map is valid, `ex1_single_valid`.
- ShapeMap Example 2: `ex2_verbatim_rejected` (trailing comma), `ex2_fixed`, `ex2_isFixed`.
- ShapeMap Example 3: `ex3_rejected_2017`, `ex3_editorsDraft` (the four associations listed in Sec. 5), `ex3_query_not_fixed`, `ex3_line4_2017`, `ex3_a_subject_2017`.
- ShapeMap terminals and literals: `atStart_token`, `chat_atStart`, `focus_case`, `literal_forms`, `literal_forms_dup`; Lex scanners: nine `example`s in `Lex.lean` (numbers, strings, LANGTAG, PN_LOCAL with trailing dot).
- ShapeMap Sec. 3 triple-pattern restrictions: `tp_two_foci`, `tp_no_focus`, `tp_literal_subject`, `tp_blank_subject`.
- ShapeMap Sec. 4 resolution: `ex3_resolved`, `ex3_resolved_fixed`, `resolve_duplicates`, `resolve_fixed_subject`; general `resolve_isFixed`, `resolveSet_noDup`.
- SHACLC Person example (Sec. 1.2): `person_valid`, `person_iso` (graph isomorphic to the document's Turtle, all 39 triples), `person_paths_blank`.
- SHACLC shapeClass snippet: `shapeClass_snippet`.
- SHACLC production rules: `imports_without_base`, `imports_initial_base`, `empty_doc`, `base_relative`, `missing_prefix`, `prefix_redeclared`, `initial_prefixes`, `nodeOr_two`, `nodeNot_and_array`, `empty_array`, `counts`, `propertyType_split`, `property_atoms`, `paths`, `literals`, `iri_with_eq`, `imports_set`.
- SHACLC grammar rejections: `targetClass_not_param`, `lessThan_node_rejected`, `directive_after_shape`, `keyword_case`, `target_plus`.
- SHACLC limits and IANA: `translate_preds`, `toRdf_preds`, `no_sh_and`, `not_expressible`, `expressible_sample`, `recommended_ending_registered`.
- Expected values are from the documents (the Person Turtle graph, the shapeClass triples, what the text says each ShapeMap example is) or written from the wording of the rules; the blank-node tables in the `Iso` proofs are witnesses only. The official SHACLC test cases (non-normative) and the ShEx test suite were not used.

## Stated claims not proved

- ShapeMap Sec. 4 implies that resolution yields a fixed ShapeMap: proved (`resolve_isFixed`), but only that its nodeSelectors are nodes and the extra members absent; with duplicates it can break the Sec. 3 uniqueness rule (`resolve_duplicates`).
- SHACLC: "Parsing the .shaclc file must produce a graph that is isomorphic to the .ttl file" (test cases): not checked against the test suite (not fetched); only the Person example.
- SHACLC: that the grammar is unambiguous and that the recursive-descent parser accepts exactly the ANTLR language is not proved; the parser is LL with greedy loops.
- That the fuel given to the lexers and the parser never runs out on any input is argued in the module notes, not proved.
- `IsoUnder` is checked, but that it coincides with RDF 1.1 graph isomorphism for all graphs (in particular the bijection condition on the target side, which here follows from the set conditions) is not proved.

## Observations

Numbered 1, 2, 3, ...; each with a verbatim quote, the section, the choice made, and a rating. None of these is in an earlier audit (there was none for these documents).

### ShapeMap Structure and Language

1. Sec. 3, Example 1: `{ "nodeSelector": "<http://data.example/node1>,` — every string in both JSON texts lacks its closing quote, so neither text is JSON (`ex1a_verbatim_not_json`, `ex1b_verbatim_not_json`). Choice: the checks use the texts with the quotes supplied; then both are invalid ShapeMaps as the text says. Rating: narrow (example).
2. Sec. 5 / Sec. 6: Example 3 has `{FOCUS a <http://schema.example/Some/Type>}@START` and the text says "The keyword "a" is a shortcut for the rdf:type ... property", but production [6] puts `iri` in the predicate position and [4] puts `'a'` in subjectTerm (so `a` can be a subject or object, never a predicate). Example 3 therefore does not parse under the printed grammar (`ex3_rejected_2017`), while `{a <p> FOCUS}` does (`ex3_a_subject_2017`). Choice: the 2017 grammar is translated as printed; the editor's-draft grammar (`predicate ::= iri | RDF_TYPE`) is offered as `Dialect.editorsDraft`, under which Example 3 gives the four associations described (`ex3_editorsDraft`). Rating: possible defect in normative text (the grammar contradicts the prose; repaired in the editor's draft).
3. Sec. 5, Example 2: `<http://data.example/#n1> @ <http://data.example/#S2>,` ends with a comma, which [1] `shapeAssociation (',' shapeAssociation)*` does not allow. Choice: rejected as printed (`ex2_verbatim_rejected`); checked without the comma. Rating: narrow (example).
4. Sec. 4: "If A's object is a focus selector or a wildcard, P's object is a fresh variable, otherwise P's subject is A's object." Choice: read as "P's object is A's object" (`toSparql`; `resolve_fixed_subject`). Rating: possible defect in normative text (editorial slip; the intended reading is clear).
5. Sec. 3 / Sec. 6: "The subject pattern may be an IRI, a focus selector or a wildcard" and the terminals list `<BLANK_NODE_LABEL>` and the prefixed-name terminals (PN_PREFIX ... PN_LOCAL_ESC), but no production uses them, and [136s] `iri ::= IRIREF` admits no prefixed names. Choice: the terminals are scanned (a blank-node label is a token) but the 2017 parser rejects them; blank-node subjects only under `Dialect.editorsDraft`. Rating: narrow (ambiguity).
6. Sec. 3 "No two shape associations in a ShapeMap may have the same combination of nodeSelector and shapeLabel" against Sec. 4 "For each triple T in G which matches P, the fixed ShapeMap has a shape association F ...": a node with two rdf:type values matched by `{FOCUS a _}` gives the same association twice, and a node selector that is also selected by a pattern repeats it, so the fixed ShapeMap the process "produces" breaks the Sec. 3 rule (`resolve_duplicates`). Choice: `resolve` is literal; `resolveSet` removes duplicates, as the editor's draft later says ("if the same shape association is imputed multiple times, it appears in the fixed ShapeMap only once"). Rating: possible defect in normative text.
7. Sec. 6: "Text is matched against the longest matching terminal" and "The <AT_START> terminal has precendence over LANGTAG": a literal written directly before `@START`, e.g. `"chat"@START`, is one LANG_STRING_LITERAL2 token (language tag `START`), so the association has no shape label and the text does not parse; a space is needed (`chat_atStart`). Choice: longest match as stated. Rating: narrow (ambiguity).
8. Sec. 6: keywords `"FOCUS"`, `"START"`, `'a'`, `"true"`, `"false"` — the document does not say whether keywords are case-sensitive (in ShEx's own notation double-quoted keywords are case-insensitive). Choice: case-sensitive (`focus_case`). Rating: narrow (ambiguity).
9. Sec. 5: "a result ShapeMap might look the same if there were no errors. It also could include a status="conformant"" — the grammar of Sec. 6 has no syntax for status, reason or appInfo, so result ShapeMaps with those members can be written only in JSON. Choice: no syntax for them; the compact grammar yields query ShapeMaps only (`parse_query`). Rating: narrow (ambiguity).
10. Sec. 3: "shapeLabel: ShEx shapeExprLabel or the string "START"" — a shapeExprLabel may be a blank node in ShEx 2, but [7] admits only an IRI or START. Choice: `ShapeLabel.bnode` exists in the structure, the grammar cannot produce it. Rating: narrow (ambiguity).

### SHACL Compact Syntax

11. Rule propertyCount: "If propertyMinCount is not "0", produce a triple ?property sh:minCount ..." — the comparison is with the string, and propertyMinCount is an INTEGER, which may carry a sign or leading zeros: `[+0..*]` and `[00..*]` produce `sh:minCount "+0"` / `"00"`, `[-1..*]` produces `sh:minCount -1`, and `[5..2]` is accepted. Choice: literal string comparison, lexical forms copied (`counts`). Rating: narrow (ambiguity).
12. Rule propertyType: "If ?iri is one of the RDF datatypes supported by SPARQL 1.1 (such as xsd:string) then produce a triple ?property sh:datatype ?iri, otherwise ?property sh:class ?iri." SPARQL 1.1 has no list of "supported datatypes"; its operator table (17.1) names xsd:integer, decimal, float, double, string, boolean, dateTime (and the derived integer types). Under that reading `ex:p xsd:date` becomes `sh:class xsd:date`, which no literal can satisfy. Choice: a parameter (`Params.isSparqlDatatype`), with the 17.1 list as the default (`propertyType_split`). Rating: possible defect in normative text (the output graph depends on an undefined list, and a natural reading gives a shape that rejects every date).
13. "Once the whole document has been completed, produce a triple ?baseURI rdf:type owl:Ontology using the final value of baseURI" together with "an optional base URI which is used as initial value for the variable ?baseURI": a document with no BASE parsed with a base URI still gets an owl:Ontology triple for that base, and the same text gives different graphs depending on how it is loaded (`imports_initial_base`). If there is no base at all and no imports, no ontology triple is produced (`empty_doc`). Choice: literal. Rating: narrow (ambiguity).
14. "Valid SHACL Compact Syntax documents must ... furthermore produce no ill-formed nodes." The document does not say what an ill-formed node is (an IRI that is not absolute after resolution? an ill-typed literal? a malformed language tag?). Choice: a parameter (`Params.wellFormed`), always true in the checks. Rating: narrow (ambiguity).
15. ANTLR rule `IRIREF : '<' (~[\u0000-\u0020=<>\"{}|^`\\] | UCHAR)* '>'` excludes `=`, which Turtle and SPARQL IRIREF allow, so IRIs with query strings such as `<http://x/?a=b>` cannot be written except with a `\u003D` escape. Choice: as printed (`scanIriBody true`). Rating: narrow (ambiguity; possibly unintended).
16. The grammar section says "Valid SHACL Compact Syntax documents must be parseable against this grammar" but does not state the ANTLR disambiguation the parser relies on (`path` followed by `propertyOr` both use `|`; `nodeOr+` against `propertyShape`). Choice: greedy LL parsing (a path takes every `|` and `/`; `ex:p ex:A|ex:B` reads `ex:A|ex:B` as a propertyOr because `ex:A` cannot continue the path). Rating: none (follows from ANTLR's behaviour).
17. Rule pathSequence: "produce a new blank node RDF list ?list" and rule path "produce a new RDF list ?list" — both mean an RDF collection; nothing stated about the empty case, which the grammar cannot produce. Choice: `mkList`. Rating: none.
18. ANTLR `PN_CHARS_BASE` stops at `[\uFDF0-\uFFFD]`; Turtle and SPARQL include `[#10000-#EFFFF]`. Prefixed names with characters outside the Basic Multilingual Plane are not SHACLC. Choice: as printed (`isPnCharsBase false`). Rating: narrow (ambiguity).
19. Rule propertyAtom: "Use ?property as context shape for any of the child elements" — under a negation or inside a propertyOr the context shape is the `?not` node or the new list member, not `?property`; the rules propertyNot and propertyOr say so. Choice: the current context shape is passed down (`trAtom`). Rating: none (wording).
20. Rule importsDecl: "add the IRI specified by IRIREF into a set ?imports" — a set, so a repeated IMPORTS gives one owl:imports triple. Choice: duplicates kept once. Rating: none.
