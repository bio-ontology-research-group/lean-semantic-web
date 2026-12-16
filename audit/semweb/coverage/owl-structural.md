# OWL 2 Web Ontology Language: Structural Specification and Functional-Style Syntax (Second Edition): Lean translation coverage

## Documents

- OWL 2 Web Ontology Language: Structural Specification and Functional-Style Syntax (Second Edition), W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-syntax/. Saved as `$DATA/semweb-audit-scratch/full/owl-structural/src/owl2-syntax.html` (text extract `owl2-syntax.txt`; the UML figures in `src/fig/`).
- OWL Errata wiki page, https://www.w3.org/2001/sw/wiki/OWL_Errata. Saved as `src/owl-errata.html` (text `errata.txt`). Entry 6 (Patel-Schneider, "Error/infelicity in syntactic constructs taking a set of arguments") concerns this document; the message it links is saved as `src/pps2014.html`.
- Scope: the whole document except the datatype details of Section 4 (Sections 4.1 to 4.8), which another agent covers. The datatype map is the parameter `DatatypeMapParam`.
- Sources of the borrowed terminals, transcribed by hand (completion pass): RFC 4646 (BCP 47, September 2006, the version the document cites), https://www.rfc-editor.org/rfc/rfc4646.txt, saved as `src/ext/rfc4646.txt`; RFC 3987, https://www.rfc-editor.org/rfc/rfc3987.txt, saved as `src/ext/rfc3987.txt`; SPARQL Query Language for RDF (W3C Recommendation 15 January 2008), https://www.w3.org/TR/2008/REC-rdf-sparql-query-20080115/, saved as `src/ext/sparql2008.html`.

Lean module: `Owl2Verify/SemWeb/Full/OwlStructuralFull.lean`, importing
`OwlStructuralFull/Syntax.lean` (abstract syntax, reserved vocabulary, grammar side conditions, structural equivalence),
`OwlStructuralFull/Restrictions.lean` (occurrences, arity, local restrictions, typing, imports, axiom closure, prefix expansion, canonical parsing),
`OwlStructuralFull/Global.lean` (Section 11 and the OWL 2 DL conditions of Section 3),
`OwlStructuralFull/Semantics.lean` (the meaning sentences of Sections 6 to 10 and the syntactic shortcuts),
`OwlStructuralFull/Lexical.lean` (the terminals borrowed from SPARQL 2008, BCP 47 and RFC 3987, transcribed from their grammars),
`OwlStructuralFull/Parser.lean` (Section 2.2 tokenisation, a first approximate tokeniser and the exact one, and the Appendix 13 grammar),
`OwlStructuralFull/Metamodel.lean` (the UML figures 1 to 23 row by row),
`OwlStructuralFull/Documents.lean` (ontology series and versions, redirection, canonical parsing of functional-style documents, checked standardising apart, the media type),
`OwlStructuralFull/Examples.lean`, `OwlStructuralFull/Examples11.lean` and `OwlStructuralFull/ExamplesComplete.lean` (the document's examples, the earlier audit's findings, the checks of the completion pass).
Namespace `Owl2Verify.SemWeb.Full.OwlStructuralFull`. The earlier fragment (`Owl2Verify/Section11.lean`, `Owl2Verify/SemWeb/OwlStructural.lean`) is not imported; its findings are re-stated against the new model.

## Summary

- 143 items in the inventory: 134 full, 0 simplified, 4 parameter, 1 omitted, 4 informative. The four informative rows are the prose meanings of Sections 6 to 9, which the document itself calls informative (the Direct Semantics is normative); their translation (Limit 1) is kept as a check. The omitted row is the decidability and rolling-up claims of Section 11.
- 6,593 lines of Lean in twelve files; 127 theorems and examples (44 in the parts, 83 in the validation files `Examples`, `Examples11`, `ExamplesComplete`, `Metamodel`, `Documents`); no `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `implemented_by`, `extern`. `#print axioms` on 54 main results shows only `propext`, `Classical.choice`, `Quot.sound`.
- The three most important limits:
  1. The meaning of each construct (Sections 6 to 10) is taken from the document's prose sentences, which the document itself calls informal (the normative semantics is the Direct Semantics). Data values, the datatype map, facets and literal values are parameters of the interpretation.
  2. Document retrieval (Sections 3.2, 3.6) and the datatype map (Section 4, lexical spaces of 5.7, facet spaces of 7.5) are parameters. The borrowed terminals (RFC 3987 IRIs, BCP 47 language tags, SPARQL prefixed names and blank-node labels) are transcribed from their grammars, but the tokeniser is checked on examples, not proved against an independent statement of longest match. Import closures and graph closures are computed with fuel; every closure is checked to be closed before it is used, so a result is either correct (proved) or `none`.
  3. The claims that the restrictions of Section 11 ensure decidability, and that anonymous individuals can be rolled up, are not proved.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2.1 | Structural specification by UML; associations are sets or lists ("ordered", "unordered") | `ClassExpression`, `DataRange`, `Axiom`, `Ontology` | full | Every argument is a `List`; whether it is a set or a list is decided by `structEq`, following the UML figures. |
| 2.1 | Structural equivalence of objects (sets compared as sets, lists as lists, atoms by equality) | `DataRange.structEq`, `ClassExpression.structEq`, `Annotation.structEq`, `Axiom.structEq`, `Ontology.structEq`, `setEqBy`, `listEqBy` | full | Checked on the document's four examples (`structEq_union_order`, `structEq_not_thing`, `structEq_duplicates`, `structEq_axiom_annotations`). |
| 2.1 | "the set of axioms of O" — duplicates removed, axioms compared up to structural equivalence | `Ontology.structEq` | full | Axiom sets compared with `setEqBy Axiom.structEq`. |
| 2.2 | BNF notation of the grammar | `Parser.lean` (one parser per nonterminal) | full | |
| 2.2 | Terminals: delimiters, whitespace, comments | `isDelimiter`, `isWhitespace`, `skipWsComment` | full | |
| 2.2 | Seven-step tokenisation procedure (longest match, delimiter rule, rejection) | `tokenizeCharsStd`, `tokenizeStd`, `lexOneStd`, `lexCandidates`, `longestPrefix` (first version `tokenizeChars`, `tokenize`, `lexOne`) | full | Step 3 is the longest match over the exact terminals of `Lexical.lean`: every terminal proposes its longest match and the longest wins. Total (fuel = input length + 1). All §2.2 examples checked (`std_tok_comment`, `std_tok_greedy`, `std_tok_literals`, `std_tok_iri_hash`); `<#comment>` is rejected, see Observation 17. The first version, with approximate character classes, is kept. |
| 2.3 | nonNegativeInteger, quotedString (escapes `\"` and `\\` only) | `Token.nat`, `lexQuoted` | full | |
| 2.3 | languageTag (BCP 47), nodeID (SPARQL BLANK_NODE_LABEL) | `matchLangtag` (RFC 4646 §2.1 `langtag`), `matchBLANK_NODE_LABEL` (SPARQL 2008 [73]), `stdLexicalParams` | full | Transcribed from the two grammars; `LexicalParams` stays as the interface and `stdLexicalParams` instantiates it. Checked on the 28 `langtag` examples and the three invalid tags of RFC 4646 Appendix B (`rfc4646_examples`, `rfc4646_invalid`). The two other valid tags of Appendix B, `i-enochian` (grandfathered) and `x-whatever` (private use), are rejected, because §2.3 names `langtag` and not `Language-Tag` (`languageTag_excludes_valid_tags`); see Observations 18 and 21. |
| 2.4 | IRIs (RFC 3987), full IRI vs abbreviated IRI | `IRI`, `matchIRI` (RFC 3987 §2.2 `IRI` rule, all sub-rules including IPv6 and IPvFuture), `stdLexicalParams` | full | A backtracking matcher over the ABNF (`Matcher`). IRIs are strings compared by equality. Checked on the RFC 3986 §1.1.2 examples and an IRI with a non-ASCII character (`rfc3987_examples`). |
| 2.4 | prefixName (SPARQL PNAME_NS), abbreviatedIRI (SPARQL PNAME_LN) | `matchPNAME_NS`, `matchPNAME_LN`, `matchPN_PREFIX`, `matchPN_LOCAL`, `isPN_CHARS_BASE`, `isPN_CHARS_U`, `isPN_CHARS` | full | SPARQL 2008 productions [71], [72], [95], [96], [98] to [100]; checked (`sparql_examples`). |
| 2.4 | Table 2: standard prefix names | `table2`, `rdf`, `rdfs`, `xsd`, `owl` | full | |
| 2.4 | Reserved vocabulary: IRIs with a Table 2 prefix | `IRI.isReserved` | full | |
| 2.4 | Table 3: reserved vocabulary of OWL 2 with special treatment | `table3` | full | 58 entries, checked by `decide`. |
| 3 | Ontology structure (ontology IRI, version IRI, imports, annotations, axioms) | `Ontology` | full | |
| 3 | Conditions for an OWL 2 ontology (first list) | `Ontology.localOWL2OK`, `IsOWL2Ontology`, `isOWL2OntologyB` | full | |
| 3 | Conditions for an OWL 2 DL ontology (second list), including imported ontologies | `LocalDL`, `IsOWL2DLOntology` | full | Takes the readings record `Readings` for the ambiguous points of Section 11. |
| 3.1 | "If an ontology has a version IRI, it MUST also have an ontology IRI" | `Ontology.iriPresenceOK` | full | |
| 3.1 | Ontology IRI and version IRI must not be reserved | `Ontology.reservedIRIsOK` | full | |
| 3.2 | Ontology documents, located by an IRI, retrieved by a protocol | `OntologyDocument`, `Store` | parameter | Retrieval is a parameter `Store : IRI → Option Ontology`: network access cannot be transcribed. |
| 3.2 | Which IRIs an ontology document SHOULD (or MAY) be accessible via (ontology IRI, version IRI, current version) | `accessibleViaOK`, `shouldBeAccessibleVia` | full | The §3.2 example with <http://www.example.com/my> checked. |
| 3.3 | Versioning: which ontology SHOULD be accessible via which IRI | `SeriesAccessible`, `shouldBeAccessibleVia` | full | The current version is part of the series (`OntologySeries.current`), no longer a free Boolean. |
| 3.1, 3.3 | Ontology series: common ontology IRI, exactly one current version, different version IRIs | `OntologySeries`, `OntologySeries.wellFormed` | full | |
| 3.3 | Publishing a new version: it replaces the document at the ontology IRI, older versions stay at their version IRIs | `publishNewVersion`, `publish_preserves`, `versioning_example` | full | The my/2.0 to my/3.0 example of §3.3 proved; `publish_preserves` needs fresh version IRIs, see Observation 19 (`versioning_conflict`). |
| 3.3 | Different ontologies SHOULD NOT share an ontology/version IRI | `namingConventionsOK` | full | |
| 3.4 | Directly imports, imports (transitive closure), import closure | `directlyImports`, `Imports`, `InImportClosure`, `importIRIs`, `importClosure` | full | Prop definitions plus a fuel-bounded computation. |
| 3.4 | Import by ontology IRI or version IRI; "MUST be accessible" | `importsResolvable` | full | |
| 3.4 | Import closure SHOULD NOT contain different versions of one ontology | `importClosureShouldOK` | full | |
| 3.4 | Axiom closure: union of axioms of the import closure, anonymous individuals standardised apart | `axiomClosure`, `standardizeApart`, `Axiom.mapAnon`, `freshNodeID`, `axiomClosureChecked`, `axiomClosureChecked_spec`, `standardizedApartOK`, `matchBLANK_NODE_LABEL_hash` | full | Renaming appends `#k` to the node IDs of the k-th ontology; `axiomClosureChecked` returns the closure only if the renamed node-ID sets are pairwise disjoint, and `axiomClosureChecked_spec` proves that. A renamed ID contains `#`, which no node ID written in a document can contain (`matchBLANK_NODE_LABEL_hash`). |
| 3.5 | Ontology annotations | `Ontology.ontologyAnnotations` | full | |
| 3.6 | Canonical parsing (collect documents, follow imports, gather declarations, populate) | `ParsingSyntax`, `cpCollect`, `cpReachable`, `cpAllDecl`, `resultStore`, `canonicalParse`, `fssSyntax` | full | `ParsingSyntax` stays generic in the concrete syntax; `fssSyntax` instantiates it with the functional-style syntax and the exact parser, so only retrieval is a parameter (3.2 row). Fuel-bounded; cyclic imports handled by the visited list (`canonicalParse_cyclic_example`). |
| 3.2, 3.6 | Redirection and alternative locations: "The result of accessing the ontology document via DI MUST be the same as if the ontology were accessed via I" | `accessVia`, `RedirectionOK`, `accessVia_eq` | full | The network is the `Store` parameter; the requirement on redirection is the Prop `RedirectionOK`, and `accessVia_eq` shows it makes redirection invisible. |
| 3.7 | ontologyDocument := { prefixDeclaration } Ontology | `parseOntologyDocument`, `pPrefixDeclaration` | full | The §3.7 example is parsed exactly (`parse_doc37`). |
| 3.7 | Prefix declarations: no repeated prefix name, Table 2 names not redeclared | `prefixDeclarationsOK` | full | Strict reading (see Observations). |
| 3.7 | Expansion of abbreviated IRIs; Table 2 prefixes usable without declaration | `lookupPrefix`, `expandAbbreviatedIRI` | full | |
| 4 | Datatype map: datatypes, lexical spaces, facets | `DatatypeMapParam` | parameter | Sections 4.1 to 4.8 belong to the other agent. |
| 5 | Entities, literals, anonymous individuals: the six entity kinds | `EntityType`, `Entity`, `Class`, `Datatype`, `ObjectProperty`, `DataProperty`, `AnnotationProperty`, `NamedIndividual` | full | |
| 5.1 | owl:Thing, owl:Nothing; reserved IRIs not usable as class IRIs | `owlThing`, `owlNothing`, `Entity.reservedOK` | full | |
| 5.2 | Datatypes: rdfs:Literal, datatype-map datatypes, or non-reserved IRIs | `Entity.reservedOK`, `rdfsLiteral` | full | |
| 5.3 | owl:topObjectProperty, owl:bottomObjectProperty; reserved IRI restriction | `owlTopObjectProperty`, `owlBottomObjectProperty`, `Entity.reservedOK` | full | |
| 5.4 | owl:topDataProperty, owl:bottomDataProperty; reserved IRI restriction | `owlTopDataProperty`, `owlBottomDataProperty`, `Entity.reservedOK` | full | |
| 5.5 | Built-in annotation properties (nine IRIs) | `builtinAnnotationProperties`, `Entity.reservedOK` | full | |
| 5.6 | Named and anonymous individuals; reserved IRI restriction | `Individual`, `Entity.reservedOK` | full | |
| 5.6 | Anonymous individuals are local to the ontology | `standardizeApart`, `axiomClosureChecked_spec` | full | See 3.4. |
| 5.7 | Literals: lexical form and datatype | `Literal` | full | |
| 5.7 | Abbreviations "abc" and "abc"@lang as rdf:PlainLiteral | `LiteralSyntax`, `LiteralSyntax.toLiteral` | full | Checked on the document's examples. |
| 5.7 | Lexical form MUST be in the lexical space of the datatype | `Literal.lexicalOK` | parameter | Uses `DatatypeMapParam.inLexicalSpace`. |
| 5.7 | Literals structurally equivalent iff same lexical form and datatype | `Literal` (derived equality) | full | Example "1" vs "+1" checked. |
| 5.8 | Declaration axioms | `Axiom.Declaration` | full | |
| 5.8.1 | Typing constraints: the set of declared entities, Table 5 implicit declarations | `declaredEntities`, `table5`, `declaredAs` | full | |
| 5.8.1 | Property typing constraints (object/data/annotation property punning forbidden) | `typingConstraints` | full | |
| 5.8.1 | Class/datatype punning forbidden | `typingConstraints` | full | |
| 5.8.1 | Typing constraints for each kind of occurrence (OPE in an object position is declared as object property, etc.) | `typingConstraints`, `Axiom.localOPEs`, `Axiom.localDPEs` | full | Checked on positive and negative cases (`typing_examples`). |
| 5.8.2 | Declaration consistency: each IRI used with a type is declared | `consistentDeclarations` | full | The a:Petre / a:Peter example checked. Takes the axiom set as argument; §5.8.2 applies it to the axiom closure of O (`consistentDeclarations dm (axiomClosure store fuel O)`), the same set as the typing constraints (Observation 10). |
| 5.9 | Metamodeling (punning), informative | `typing_examples` | full | Informative; shown allowed by the typing constraints. |
| 6.1 | Object property expressions; ObjectInverseOf of a named property only | `ObjectPropertyExpression` | full | Double inverse rejected by the parser (`parse_no_double_inverse`). |
| 6.1.1 | Meaning of ObjectInverseOf | `Interp.ope`, `Interp.ope_INV`, `inverse_assertion` | informative | Section 1 of the document: "the informal descriptions of the semantics of OWL 2 constructs in this document are informative; the Direct Semantics and the RDF-Based Semantics are precisely specified in separate documents". The Lean translation of the prose is kept as a check. |
| 6.2 | Data property expressions are data properties | `DataPropertyExpression` | full | |
| 7 | Data ranges and their arity; the arity of every data range of the document is 1 | `DataRange`, `DataRange.arity`, `DataRange.arity_eq_one` | full | Proved for every grammatical data range. |
| 7.1 | DataIntersectionOf: at least two, same arity | `DataRange.DataIntersectionOf`, `DataRange.grammarOK`, `DataRange.sameArityOK` | full | |
| 7.2 | DataUnionOf: at least two, same arity | `DataRange.DataUnionOf`, `DataRange.grammarOK`, `DataRange.sameArityOK` | full | |
| 7.3 | DataComplementOf | `DataRange.DataComplementOf` | full | |
| 7.4 | DataOneOf: at least one literal | `DataRange.DataOneOf`, `DataRange.grammarOK` | full | |
| 7.5 | DatatypeRestriction: datatype, at least one facet-value pair | `DataRange.DatatypeRestriction`, `DataRange.grammarOK` | full | |
| 7.5 | Facets MUST be in the facet space of the datatype | `DataRange.facetsOK` | parameter | Uses `DatatypeMapParam.inFacetSpace`. |
| 7.1-7.5 | Meaning of data ranges | `DataRange.sem` | informative | Section 1 of the document: "the informal descriptions of the semantics of OWL 2 constructs in this document are informative; the Direct Semantics and the RDF-Based Semantics are precisely specified in separate documents". The Lean translation of the prose is kept as a check (complement relative to tuples of matching arity). |
| 8.1.1 | ObjectIntersectionOf (at least two) | `ClassExpression.ObjectIntersectionOf`, `ClassExpression.grammarOK` | full | |
| 8.1.2 | ObjectUnionOf (at least two) | `ClassExpression.ObjectUnionOf`, `ClassExpression.grammarOK` | full | |
| 8.1.3 | ObjectComplementOf | `ClassExpression.ObjectComplementOf` | full | |
| 8.1.4 | ObjectOneOf (at least one) | `ClassExpression.ObjectOneOf`, `ClassExpression.grammarOK` | full | |
| 8.2.1 | ObjectSomeValuesFrom; shortcut for ObjectMinCardinality( 1 OPE CE ) | `ClassExpression.ObjectSomeValuesFrom`, `ClassExpression.shortcut`, `ClassExpression.shortcut_sound` | full | Shortcut proved meaning-preserving. |
| 8.2.2 | ObjectAllValuesFrom; shortcut via ObjectMaxCardinality 0 | `ClassExpression.ObjectAllValuesFrom`, `ClassExpression.shortcut_sound` | full | |
| 8.2.3 | ObjectHasValue; shortcut via ObjectSomeValuesFrom and ObjectOneOf | `ClassExpression.ObjectHasValue`, `ClassExpression.shortcut_sound` | full | |
| 8.2.4 | ObjectHasSelf | `ClassExpression.ObjectHasSelf` | full | |
| 8.3.1 | ObjectMinCardinality; missing CE is owl:Thing | `ClassExpression.ObjectMinCardinality`, `ClassExpression.semOpt` | full | |
| 8.3.2 | ObjectMaxCardinality | `ClassExpression.ObjectMaxCardinality`, `meg_megan` | full | The document's entailment SameIndividual( a:Meg a:Megan ) proved. |
| 8.3.3 | ObjectExactCardinality; shortcut as intersection of min and max | `ClassExpression.ObjectExactCardinality`, `ClassExpression.shortcut_sound` | full | |
| 8.4 | Data property restrictions with n data properties and an n-ary data range | `ClassExpression.dataArityOK` | full | With only unary ranges, n ≥ 2 never passes (`arity_examples`). |
| 8.4.1 | DataSomeValuesFrom; shortcut for one property | `ClassExpression.DataSomeValuesFrom`, `ClassExpression.shortcut_sound` | full | |
| 8.4.2 | DataAllValuesFrom; shortcut for one property | `ClassExpression.DataAllValuesFrom`, `ClassExpression.shortcut_sound` | full | |
| 8.4.3 | DataHasValue; shortcut | `ClassExpression.DataHasValue`, `ClassExpression.shortcut_sound` | full | |
| 8.5.1 | DataMinCardinality; missing DR is rdfs:Literal | `ClassExpression.DataMinCardinality`, `DataRange.semOpt` | full | |
| 8.5.2 | DataMaxCardinality | `ClassExpression.DataMaxCardinality` | full | |
| 8.5.3 | DataExactCardinality | `ClassExpression.DataExactCardinality` | full | |
| 8 | Meaning of class expressions | `ClassExpression.sem` | informative | Section 1 of the document: "the informal descriptions of the semantics of OWL 2 constructs in this document are informative; the Direct Semantics and the RDF-Based Semantics are precisely specified in separate documents". The Lean translation of the prose is kept as a check. |
| 9 | Axioms: the full set of axiom kinds, each with axiom annotations | `Axiom` (37 constructors), `Axiom.category`, `Axiom.annotations` | full | |
| 9 | "Axiom annotations have no effect on the semantics of axioms" | `Axiom.withAnnotations`, `Axiom.sat_withAnnotations` | full | |
| 9.1.1 | SubClassOf | `Axiom.SubClassOf`, `Axiom.sat` | full | |
| 9.1.2 | EquivalentClasses (at least two); shortcut via two SubClassOf | `Axiom.EquivalentClasses`, `Axiom.shortcut_sound` | full | |
| 9.1.3 | DisjointClasses (at least two); shortcut | `Axiom.DisjointClasses`, `Axiom.shortcut_sound` | full | Positional reading; see erratum 6 in Observations. |
| 9.1.4 | DisjointUnion (at least two); shortcut | `Axiom.DisjointUnion`, `Axiom.shortcut_sound` | full | |
| 9.2.1 | SubObjectPropertyOf with ObjectPropertyChain (at least two) | `Axiom.SubObjectPropertyOf`, `SubObjectPropertyExpression`, `Interp.chain` | full | |
| 9.2.2 | EquivalentObjectProperties; shortcut | `Axiom.EquivalentObjectProperties`, `Axiom.shortcut_sound` | full | |
| 9.2.3 | DisjointObjectProperties | `Axiom.DisjointObjectProperties` | full | |
| 9.2.4 | InverseObjectProperties; shortcut | `Axiom.InverseObjectProperties`, `Axiom.shortcut_sound` | full | Uses INV (see Observations). |
| 9.2.5 | ObjectPropertyDomain; shortcut | `Axiom.ObjectPropertyDomain`, `Axiom.shortcut_sound` | full | |
| 9.2.6 | ObjectPropertyRange; shortcut | `Axiom.ObjectPropertyRange`, `Axiom.shortcut_sound` | full | |
| 9.2.7 | FunctionalObjectProperty; shortcut | `Axiom.FunctionalObjectProperty`, `Axiom.shortcut_sound` | full | |
| 9.2.8 | InverseFunctionalObjectProperty; shortcut | `Axiom.InverseFunctionalObjectProperty`, `Axiom.shortcut_sound` | full | Uses INV. |
| 9.2.9 | ReflexiveObjectProperty; shortcut | `Axiom.ReflexiveObjectProperty`, `Axiom.shortcut_sound` | full | |
| 9.2.10 | IrreflexiveObjectProperty; shortcut | `Axiom.IrreflexiveObjectProperty`, `Axiom.shortcut_sound` | full | |
| 9.2.11 | SymmetricObjectProperty; shortcut | `Axiom.SymmetricObjectProperty`, `Axiom.shortcut_sound` | full | Uses INV. |
| 9.2.12 | AsymmetricObjectProperty | `Axiom.AsymmetricObjectProperty` | full | |
| 9.2.13 | TransitiveObjectProperty; shortcut via a chain | `Axiom.TransitiveObjectProperty`, `Axiom.shortcut_sound` | full | |
| 9.3.1 | SubDataPropertyOf | `Axiom.SubDataPropertyOf` | full | |
| 9.3.2 | EquivalentDataProperties; shortcut | `Axiom.EquivalentDataProperties`, `Axiom.shortcut_sound` | full | |
| 9.3.3 | DisjointDataProperties | `Axiom.DisjointDataProperties` | full | |
| 9.3.4 | DataPropertyDomain; shortcut | `Axiom.DataPropertyDomain`, `Axiom.shortcut_sound` | full | |
| 9.3.5 | DataPropertyRange; arity 1; shortcut | `Axiom.DataPropertyRange`, `Axiom.dataPropertyRangeOK`, `Axiom.shortcut_sound` | full | |
| 9.3.6 | FunctionalDataProperty; shortcut | `Axiom.FunctionalDataProperty`, `Axiom.shortcut_sound` | full | |
| 9.4 | DatatypeDefinition; arity 1; defined datatype not in the datatype map, not in restrictions or literals | `Axiom.DatatypeDefinition`, `Axiom.datatypeDefinitionOK` | full | The SSN example checked with two violations (`datatypeDefinition_examples`). |
| 9.5 | HasKey; m or n larger than zero; named individuals only | `Axiom.HasKey`, `Axiom.hasKeyOK`, `Interp.named` | full | |
| 9.6 | Assertions: SameIndividual, DifferentIndividuals (at least two), ClassAssertion, (Negative)ObjectPropertyAssertion, (Negative)DataPropertyAssertion | `Axiom` constructors, `Axiom.grammarOK`, `Axiom.sat` | full | |
| 9 | Meaning of axioms | `Axiom.sat`, `EntailsProse` | informative | Section 1 of the document: "the informal descriptions of the semantics of OWL 2 constructs in this document are informative; the Direct Semantics and the RDF-Based Semantics are precisely specified in separate documents". The Lean translation of the prose is kept as a check. |
| 10 | Annotations: annotation property, value (anonymous individual, IRI, literal), nested annotations | `Annotation`, `AnnotationValue` | full | |
| 10.1 | Annotations of ontologies, axioms and annotations | `Ontology.ontologyAnnotations`, `Axiom.annotations`, `Annotation.subAnnotations` | full | |
| 10.2.1 | AnnotationAssertion (subject IRI or anonymous individual) | `Axiom.AnnotationAssertion`, `AnnotationSubject` | full | |
| 10.2.2 | SubAnnotationPropertyOf | `Axiom.SubAnnotationPropertyOf` | full | |
| 10.2.3 | AnnotationPropertyDomain | `Axiom.AnnotationPropertyDomain` | full | |
| 10.2.4 | AnnotationPropertyRange | `Axiom.AnnotationPropertyRange` | full | |
| 10.2 | Annotation axioms have no semantic meaning | `Axiom.sat` | full | Always satisfied. |
| 11.1 | INV, AllOPE(Ax) | `INV`, `INV_INV`, `allOPE` | full | |
| 11.1 | Composite object property expressions | `composite` | full | |
| 11.1 | The relation →, its five conditions, "smallest" | `baseEdges`, `arrowEdges`, `ArrowConditions`, `arrowEdges_conditions`, `arrowEdges_least`, `EquivReading` | full | The n-ary EquivalentObjectProperties gap (OWLSTRUCT-1) is the `literal` reading; `pairwise` is the repair. |
| 11.1 | →* reflexive-transitive closure; simple object property expressions | `ArrowStar`, `Simple`, `simpleB`, `simpleB_correct` | full | Decision procedure proved correct; hasUncle example checked (`uncle_simple`). |
| 11.2 | Restriction on owl:topDataProperty | `topDataPropertyOK` | full | |
| 11.2 | Restrictions on datatypes: each datatype in exactly one of three groups | `datatypesIn`, `definitionCount`, `datatypesExactlyOneOK` | full | |
| 11.2 | Restrictions on datatypes: a strict order on datatypes exists | `DatatypeOrderExists`, `datatypeOrder_iff_acyclic`, `datatypeOrderB`, `datatypeOrderB_correct` | full | SSN/TIN/TaxNumber example and its cyclic extension proved (`tax_order`). |
| 11.2 | Restriction on simple roles | `ClassExpression.mustBeSimple`, `Axiom.mustBeSimple`, `SimpleRolesOK`, `simpleRolesB`, `simpleRolesB_correct`, `SimpleScope` | full | Both scope readings defined; difference shown (`scope_readings`). |
| 11.2 | Restriction on the property hierarchy (strict order exists with three conditions) | `ChainOK`, `PropertyHierarchyOK`, `propertyHierarchyB`, `propertyHierarchyB_correct`, `chainOptions`, `hierClosureN`, `hierClosureN_least`, `certificate_of_order` | full | Complete decision: each chain axiom needs one of finitely many pairs, every choice is closed under transitivity and the inverse rule, and an order exists iff some choice gives a strict closure (`propertyHierarchyB_correct`: `some b` means the Prop holds iff `b`). The earlier sound-only checker `hierarchyCertificateB` is kept. The three examples decided (`hierarchy_decided`). |
| 11.2 | Anonymous individuals: not in SameIndividual, DifferentIndividuals, negative assertions; not in ObjectOneOf, ObjectHasValue | `anonAxiomTypesOK`, `anonClassExpressionsOK` | full | |
| 11.2 | Anonymous individual graph is a forest | `anonVertices`, `anonEdges`, `Connected`, `AnonForest`, `anonForestB`, `anonForestB_correct`, `bridgesB_correct` | full | "partition F into zero or more disjoint undirected trees" is defined as: no loops and every edge is a bridge (removing it disconnects its ends), the usual characterisation of a forest. Decided by `anonForestB`, proved correct. The first-version leaf peeling (`peel`, `anonForest`) is kept but no longer used. |
| 11.2 | At most one assertion per edge; each tree has a suitable root | `anonPairsOK`, `AnonRootCond`, `goodRoot`, `anonRootB`, `anonRootB_correct`, `AnonymousIndividualsRestriction`, `anonymousIndividualsB_correct`, `AnonCond3Reading` | full | Trees are connected components of the graph (`Connected`); the root condition is decided and proved correct. Both readings of the third condition (`francis_readings`, `francis_restriction`). |
| 11.2 | Global restrictions together | `GlobalRestrictions`, `Readings`, `globalRestrictionsB`, `globalRestrictionsB_correct` | full | All conditions decided together; the hasAunt example passes (`aunt_global`). |
| 11 | "These restrictions ensure ... decidability", "can be transformed to an equivalent ontology without anonymous individuals" | — | omitted | Claims about reasoning; see Stated claims. |
| 12 | Internet media type, file extension, Macintosh file type | `MediaTypeRegistration`, `owlFunctionalMediaType` | full | Transcribed as data (text/owl-functional, charset UTF-8, magic "Prefix"/"Ontology", .ofn, TEXT, no base IRI construct, COMMON). |
| 13.1 | General definitions of the grammar (terminals, IRI, ontologyDocument, prefixes) | `Token`, `pIRI`, `pNodeID`, `pLiteral`, `pNat`, `parseOntologyDocumentStd`, `stdLexicalParams` | full | Exact terminals (`Lexical.lean`); the §3.7 document parsed (`std_parse_doc37`), relative IRIs rejected (`std_parse_relative`). |
| 13.2 | Grammar productions for entities, literals, expressions | `pEntity`, `pOPE`, `pIndividual`, `pDataRange`, `pClassExpression`, `pAnnotation`, `pAnnotationValue`, `pAnnotationSubject` | full | One alternative per production; fuel = token count. |
| 13.2 | Grammar productions for axioms | `pAxiom` | full | All 37 axiom productions. |
| 13.2 | Grammar productions for ontologies and imports | `pOntology` | full | |
| 13 | Minimum argument counts in the grammar ({ X } after X, etc.) | `pDataRange`, `pClassExpression`, `pAxiom`, `pDPEsThenRange` (parser); `DataRange.grammarOK`, `ClassExpression.grammarOK`, `Axiom.grammarOK`, `Ontology.grammarOK` (abstract syntax) | full | The parser now rejects too few arguments for every production with a minimum (`parse_counts`); `grammarOK` checks the same on abstract syntax. |
| 2.1, 5.8 | UML figures: which associations are ordered or unordered, multiplicities | `Metamodel.associations` (115 association ends), `fig1_rows` to `fig19_rows`, `single_valued_rows` | full | Every association end of Figures 1 to 23 with its multiplicity, ordering and Lean field. For each multi-valued end a theorem checks that `structEq` treats it as a set or as an ordered list and that `grammarOK` enforces the lower bound. |
| 2.1 | UML generalisations and abstract classes of Figures 2 to 23 | `Metamodel.generalizations` (91 arrows), `Metamodel.abstractClasses` (14) | full | Each subclass is a constructor of the Lean type of its superclass. |
| 2.1 | UML attributes (arity, nodeID, lexicalForm, cardinality) | `Metamodel.attributes` (16 rows) | full | `cardinality : UnlimitedNatural` read as `Nat`, see Observation 20. |

## Validation

- The document's examples, checked by `decide` (kernel evaluation; `decide +kernel` for the two longer parse checks): the four structural-equivalence examples of Section 2.1 and the annotated-axiom example of Section 9; literals "1" vs "+1"; the literal abbreviations of 5.7; all seven tokenisation examples of Section 2.2; the Section 3.7 example document parsed into the expected ontology (abbreviated IRI `:Child` expanded, `owl:` and `rdfs:` used undeclared); redeclaring `owl:` rejected; `ObjectInverseOf( ObjectInverseOf( a:p ) )` rejected; the declaration-consistency example of 5.8.2 (a:Petre / a:Peter); typing positives and negatives; the arity example of 7.1; HasKey with no keys; the SSN datatype definition and two violations of 9.4.
- Section 11 examples, proved: the hasUncle simplicity example (`uncle_simple`, through the proved decision procedure); the SSN/TIN/TaxNumber datatype order and its cyclic extension (`tax_order`); the three property hierarchy examples (`aunt_hierarchy` via the proved-sound checker, `cyclic_hierarchy` by a hand proof that follows the document's argument, `sibling_hierarchy`); the Francis example and both negative anonymous-individual examples.
- Prose entailments proved: SameIndividual( a:Meg a:Megan ) (8.3.2) and the inverse property assertion (6.1.1).
- Structural facts proved: every grammatical data range has arity 1 (`DataRange.arity_eq_one`); every class-expression and axiom shortcut of Sections 8 and 9 preserves meaning (`ClassExpression.shortcut_sound`, `Axiom.shortcut_sound`); axiom annotations do not change meaning (`Axiom.sat_withAnnotations`); `arrowEdges` meets the five conditions and is the least such relation; the datatype order exists iff the definitions are acyclic.
- Earlier findings re-stated against the full model: OWLSTRUCT-1 (`equiv_readings`: with `EquivalentObjectProperties( r s t )`, `TransitiveObjectProperty( t )`, `FunctionalObjectProperty( r )` the simple-role restriction passes under the literal text, fails under the pairwise reading, and `equiv_r_transitive` proves r is transitive in every model); OWLSTRUCT-4 (`francis_readings`: the literal third condition rejects the document's own Francis example).
- Completion pass (December 2026), exact tokenizer and parser: every §2.2 example through `tokenizeStd` (`std_tok_comment`, `std_tok_greedy`, `std_tok_literals`, `std_tok_iri_hash`, `std_tok_mixed`); the §3.7 document through `parseOntologyDocumentStd` (`std_parse_doc37`); a relative ontology IRI rejected (`std_parse_relative`); too few arguments rejected for ObjectUnionOf, EquivalentClasses and DataOneOf (`parse_counts`).
- Completion pass, borrowed terminals checked against the examples of their own sources, transcribed by hand (downloaded files were only read): the 28 `langtag` examples and the three invalid tags of RFC 4646 Appendix B (`rfc4646_examples`, `rfc4646_invalid`), and the two valid non-`langtag` tags of Appendix B against RFC 4646's `Language-Tag` (`languageTag_excludes_valid_tags`, second correction pass); the eight example URIs of RFC 3986 §1.1.2 plus an IRI with a non-ASCII character, and two non-IRIs (`rfc3987_examples`); SPARQL prefixed names and blank-node labels (`sparql_examples`).
- Completion pass, Section 11 decided by the complete procedures: the three property-hierarchy examples (`hierarchy_decided`, `cyclic_not_ok`), the Francis example under both readings and the two negative anonymous-individual examples (`anon_decided`, `francis_restriction`), and all global restrictions on the hasAunt example (`aunt_global`).
- Completion pass, documents: the §3.2 redirection example (<http://www.example.com/my> stored at <file:///usr/local/ontologies/example.owl>), the §3.3 versioning example (my/2.0 to my/3.0, `versioning_example`), canonical parsing of two functional-style documents that import each other (`canonicalParse_cyclic_example`).
- Completion pass, UML: one theorem per figure with multi-valued associations (`fig1_rows`, `fig6_rows`, `fig7_rows`, `fig10_rows`, `fig13_rows`, `fig14_rows`, `fig16_rows`, `fig18_rows`, `fig19_rows`, `single_valued_rows`).
- `#print axioms` on 54 main results (scratch file `complete/Axioms.lean`, outside the repository): only `propext`, `Classical.choice`, `Quot.sound`.

## Stated claims not proved

- Section 11: the restrictions "are necessary in order to guarantee decidability of the basic reasoning problems for OWL 2 DL", and the datatype restriction "is necessary to ensure validity of Theorem DS1" (Direct Semantics; refuted as stated by the Direct Semantics agent and the earlier audit).
- Section 11.2: "each OWL 2 DL ontology with anonymous individuals can be transformed to an equivalent ontology without anonymous individuals" (rolling-up).
- Section 2.2: the exact tokeniser implements the steps directly, but it is not proved against an independent statement of the longest-match rule; it is checked on the document's examples.
- First-version code kept for reference and not proved: the leaf-peeling forest test `peel`/`anonForest` (superseded by `anonForestB`, proved) and the completeness of `hierarchyCertificateB` (superseded by `propertyHierarchyB`, proved complete).
- Section 3.4: `freshNodeID` alone is not proved fresh; `axiomClosureChecked` checks freshness on each input instead.

## Observations

1. **Sections 9.2.4, 9.2.8, 9.2.11: ungrammatical shortcuts.** 9.2.8: "InverseFunctionalObjectProperty( OPE ) ... SubClassOf( owl:Thing ObjectMaxCardinality( 1 ObjectInverseOf( OPE ) ) )"; similar wording in 9.2.4 and 9.2.11. When OPE is itself `ObjectInverseOf( P )` the result `ObjectInverseOf( ObjectInverseOf( P ) )` is not allowed by the grammar (6.1: inverse of an object property only). Choice: use INV(OPE) of Section 11.1, which the shortcut theorems need. Not in the earlier audit. Minor (editorial); possibly new.
2. **Section 11.1: the inverse of owl:topObjectProperty is simple.** "OPE is composite ... if OPE is equal to owl:topObjectProperty or owl:bottomObjectProperty". `ObjectInverseOf( owl:topObjectProperty )` is not equal to it and has no → edges, so it is simple although owl:topObjectProperty is not and both have the same extension (`top_inverse_simple`). It can therefore be used where simple properties are required (for example in a cardinality restriction or a DisjointObjectProperties axiom). Choice: literal text. Not in the earlier audit. Possibly new; I did not check whether this matters for decidability.
3. **Section 11.2: scope of "contains only simple object properties".** Read literally, every object property expression anywhere inside an ObjectMaxCardinality (including inside its filler) must be simple; the evident intent is only the restriction's own property. `SimpleScope.contained` vs `.own` (chosen), difference in `scope_readings`. Not in the earlier audit.
4. **Section 11.2 Restriction on the Property Hierarchy, example: the printed order is not a valid order.** "it can be readily verified that the partial order < given below fulfills the above conditions" lists four pairs. As printed they are neither transitive (hasFather < hasUncle < hasAuntInLaw but not hasFather < hasAuntInLaw) nor closed under the first condition ("OP1 < OP2 if and only if INV(OP1) < OP2"). Their closure is a valid order (`aunt_hierarchy_decide`). Choice: certificate = closure. Editorial; not in the earlier audit.
5. **Section 11.2: n-ary EquivalentObjectProperties gives no → edges.** "if Ax contains an axiom EquivalentObjectProperties( OPE1 OPE2 )". Known from the earlier audit (OWLSTRUCT-1); re-stated as `equiv_readings` and `equiv_r_transitive`. Choice: `EquivReading.literal` by default, `pairwise` available.
6. **Section 11.2: third anonymous-individual condition rejects the document's own example.** Known (OWLSTRUCT-4); re-stated as `francis_readings`. Choice: `AnonCond3Reading.literal` by default, `perNamed` available.
7. **Erratum 6: set-valued arguments.** `DisjointClasses( foo foo bar )` is structurally equivalent to `DisjointClasses( foo bar )` (set reading) but the positional meaning "CE[i] and CE[j] ... i ≠ j" makes the first force foo to be empty (`erratum6_structEq`, `erratum6_semantics`). Known (errata entry 6, mentioned in the earlier audit).
8. **Section 3.7: "MUST NOT declare a prefix name listed in Table 2".** Read strictly, even `Prefix( owl:=<http://www.w3.org/2002/07/owl#> )`, the usual header written by tools, makes a document invalid (`parse_rejects_owl_prefix`). Choice: strict. Tool practice not checked. Not in the earlier audit.
9. **Section 11.2 restriction on owl:topDataProperty.** "owl:topDataProperty ... occurs in Ax only in the superDataPropertyExpression part of SubDataPropertyOf axioms" literally forbids `Declaration( DataProperty( owl:topDataProperty ) )`. Choice: literal (declarations count). Minor.
10. **Section 5.8.2 / 5.8.1: which axioms are checked.** Declaration consistency speaks of "the axiom closure of O" while 5.8.1's typing constraints speak of "Ax"; ontology annotations are outside Ax, so their annotation properties are not typing-checked. Choice: axioms only. Minor. Review: refuted, both sections range over the axiom closure and leaving ontology annotations out is intended. (Correction, December 2026: "the axiom closure of O" and "Ax" are the same set, so there is no difference of scope; the Lean checks `typingConstraints` and `consistentDeclarations` both take that set.)
11. **Section 9.4: scope of "MUST NOT occur in datatype restrictions or literals".** Not stated whether this ranges over the ontology or its axiom closure. Choice: each ontology's own axioms (`Ontology.localOWL2OK` checks `Axiom.datatypeDefinitionOK O.axioms` for every ontology of the import closure). (Correction, December 2026: this entry earlier said the choice was the axiom closure; the code has always used each ontology's own axioms.) Minor. Review: refuted, a defined datatype has an empty lexical space wherever it is defined, so no outcome changes.
12. **Section 11.2 anonymous individual graph.** "contains an (undirected) edge ... for each assertion" suggests a multigraph; the second condition then forbids parallel edges, which the forest condition would already reject in a multigraph. Choice: simple graph for the forest test so that the second condition is not redundant. Minor. Review: refuted, a redundant condition; no input is classified differently.
13. **Section 8.4: n-ary data property restrictions.** Data ranges of arity n ≥ 2 do not exist in this document ("the arity of a datatype must be one", Figure caption; all constructors preserve arity), so DataSomeValuesFrom with two or more properties can never be well-formed (`arity_examples`). Intended as a hook for extensions; noted only. Review: refuted, intentional hook (§7 and §8.4 say so).
14. **Section 9.3.2 editorial.** EquivalentDataProperties "can be seen as a syntactic shortcut for the following axiom" followed by two axioms. Editorial.
15. **UML figure vs text.** The UML figure for data property restrictions (`fig/C_datamodal`) labels the literal attribute "lexicalValue : String"; the text (5.7) uses "lexical form". Editorial. (Completion pass: Figure 21, data property assertions, `fig/A_abox3`, uses the same label; Figures 2, 6, 22 and 23 say "lexicalForm". Recorded in `Metamodel.attributes`.) Review (2nd round): already audited, XOWL-1 (NOWL-15); the second figure is confirmed.
16. **Section 8.2.1 proviso.** "Provided that OPE is simple" for the ObjectSomeValuesFrom shortcut is not needed for the meaning (`ClassExpression.shortcut_sound` holds for every OPE); it only keeps the shortcut inside OWL 2 DL. Noted only. Review: refuted, the proviso is needed to stay in OWL 2 DL.
17. **Section 2.2: `<#comment>` "should be recognized as a full IRI with value #comment".** But `fullIRI` is "an IRI as defined in [RFC3987], enclosed in a pair of < (U+3C) and > (U+3E) characters", and Section 2.4 says "Each IRI MUST be absolute (i.e., not relative)"; `#comment` is a relative reference, not an RFC 3987 `IRI`. Choice: the exact tokenizer follows RFC 3987 and rejects it (`std_tok_iri_hash`); the first-version tokenizer accepts it (`tok_iri_hash`). The example is meant to show that `#` inside `<...>` does not start a comment, which both tokenizers respect. Editorial; possibly new. Review (2nd round): CONFIRMED-NARROW, XOWL-2 (the example contradicts the grammar; its point, that `#` inside `<...>` does not start a comment, stands).
18. **Section 2.3: "matching the langtag production from [BCP 47]".** RFC 4646 §2.2.9 makes a tag well-formed only if it matches the ABNF and its extension singletons do not repeat; the production alone accepts `ar-a-aaa-b-bbb-a-ccc`, which RFC 4646 Appendix B lists as invalid. Choice: the production only (`matchLangtag`), as §2.3 says; `noRepeatedSingleton` gives the extra check (`rfc4646_invalid`). Minor. Review (2nd round): refuted, XOWL-3: §2.3 deliberately names the production, not BCP 47 well-formedness, and no OWL text asks for more; the translation follows the text and nothing is a defect here.
19. **Sections 3.1 and 3.3: a version IRI equal to the ontology IRI.** §3.1: "The version IRI MAY be, but need not be, equal to the ontology IRI." If an older version used the ontology IRI as its version IRI, then after a new version is published §3.3 asks for the old one to stay accessible via its version IRI and for the new one to be accessible via the ontology IRI, which is the same IRI (`versioning_conflict`). Choice: `publish_preserves` assumes fresh version IRIs different from the ontology IRI. Minor (SHOULD-level conventions). Review (2nd round): CONFIRMED-NARROW, XOWL-4 (SHOULD-level publishing conventions; §3.3 itself says each version gets "a different version IRI", so a version may use the ontology IRI only while it is current). The doc comment of `versioning_conflict` now says that it treats the SHOULDs as hard requirements.
20. **UML figures 9 and 11: `cardinality : UnlimitedNatural`.** UML's UnlimitedNatural includes the unbounded value `*`, but the grammar uses `nonNegativeInteger` and the semantics needs a number. Choice: `Nat`. Editorial. Review (2nd round): CONFIRMED-NARROW, XOWL-5 (editorial; UML 2 has no plain natural-number primitive type).
21. **Section 2.3: `langtag` excludes private-use and grandfathered tags** (found by the reviewer, XOWL-17, from Observation 18 and `rfc4646_examples`). §2.3: "a nonempty sequence of characters matching the langtag production from [BCP 47]"; RFC 4646 §2.1: "Language-Tag = langtag / privateuse / grandfathered", and Appendix B lists "x-whatever" and "i-enochian" as valid tags. Read literally, an OWL 2 `languageTag` excludes these two classes of tags (`languageTag_excludes_valid_tags`); the tested parsers accept them. Choice: the literal production (`matchLangtag`), as before; `matchLanguageTag` states BCP 47's wider set for comparison. Probably unintended. Review (2nd round): CONFIRMED-NARROW, XOWL-17.

## Completion pass (December 2026)

Rows moved to full (15): 2.2 tokenisation (exact tokenizer `tokenizeStd`); 2.3 languageTag and nodeID and 2.4 IRIs (parameter, now transcribed from RFC 4646, SPARQL 2008 and RFC 3987); 3.3 versioning (current version now part of `OntologySeries`); 3.4 axiom closure and 5.6 locality of anonymous individuals (checked standardising apart, `axiomClosureChecked_spec`); 3.6 canonical parsing (`fssSyntax` with the real parser); 3.6 redirections (omitted, now `RedirectionOK`, `accessVia_eq`); 11.2 property hierarchy (complete decision, `propertyHierarchyB_correct`); 11.2 forest and 11.2 roots (`anonForestB_correct`, `anonRootB_correct`); 12 media type (omitted, now data); 13.1 terminals; 13 minimum argument counts (now enforced by the parser); UML figures (now `Metamodel.lean`).

Rows added (6): 2.4 prefixName and abbreviatedIRI; 3.2 accessibility rules; 3.1/3.3 ontology series; 3.3 publishing a new version; UML generalisations and abstract classes; UML attributes.

Corrections from the review (`audit/semweb/newdefects/owl-core.md`, NOWL-1 to NOWL-16): Observations 10, 11, 12, 13 and 16 marked "Review: refuted". Observation 10 and the 5.8.2 row said declaration consistency is applied to the axioms of O; both 5.8.1 and 5.8.2 use the axiom closure, and the note now says so. Observation 11 claimed the axiom closure as the choice while the code checks each ontology's own axioms; the text now describes the code. The doc comment of `arity_examples` now calls n-ary data ranges an intended hook (NOWL-13). No Lean theorem claimed a refuted point as a defect; the confirmed ones (NOWL-1, 2, 3, 8, 9 and the editorial NOWL-4, 14, 15) stay as they were.

Other changes: `GlobalRestrictions` now uses the proved `AnonymousIndividualsRestriction` instead of the leaf-peeling Boolean `anonymousIndividualsOK` (the old definitions are kept). The first-version tokenizer and parser (`tokenize`, `parseOntologyDocument`) are kept and marked as approximate. No declaration was renamed or deleted.

New observations: 17 (`<#comment>` is not an RFC 3987 IRI), 18 (BCP 47 production versus well-formedness), 19 (version IRI equal to the ontology IRI), 20 (UML `UnlimitedNatural` cardinalities); Observation 15 extended to Figure 21.

What remains and why: the meaning rows (6.1.1, 7.1-7.5, 8, 9) stay simplified because the document's meaning sentences are informal and the normative semantics is another document (Direct Semantics); retrieval (3.2), the datatype map (4) and the lexical and facet spaces it supplies (5.7, 7.5) stay parameters because they belong to the network or to Section 4, which another agent covers; the decidability and rolling-up claims of Section 11 stay omitted because they are theorems about reasoning, not part of the syntax.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-owl.md` (XOWL-1 to XOWL-5 and XOWL-17 concern this file).

Corrections:
- XOWL-17 (CONFIRMED-NARROW): the 2.3 row said the language-tag check covered "all language tags of RFC 4646 Appendix B", while `rfc4646_examples` proves that two valid tags of that appendix (`i-enochian`, `x-whatever`) are rejected. The row and the Validation entry now say which tags are checked and that these two are excluded by the literal reading. New Observation 21 records the point. New declarations in `ExamplesComplete.lean`: `matchPrivateuseTag`, `matchGrandfatheredTag`, `matchLanguageTag` (RFC 4646 `Language-Tag`, for comparison only; the OWL model still uses `langtag`) and the theorem `languageTag_excludes_valid_tags`. The doc comment of `rfc4646_examples` now points to Observation 21.
- XOWL-3 (REFUTED): "Review (2nd round): refuted" added to Observation 18. No Lean theorem presented it as a defect (`rfc4646_invalid` only states that the production accepts the tag and that RFC 4646 well-formedness does not); unchanged.
- XOWL-4 (CONFIRMED-NARROW): the doc comment of `versioning_conflict` now says that it treats the §3.3 SHOULDs as hard requirements and gives the sensible reading. Statement unchanged.
- XOWL-1 (already audited, NOWL-15), XOWL-2, XOWL-5 (CONFIRMED-NARROW): review line added to Observations 15, 17, 20. The reviewer found `std_tok_iri_hash` / `tok_iri_hash` faithful; no Lean change.
- The wrong attribution of OWL erratum 9 that the reviews mention (the RL-checker wording called "known editorial erratum no. 9") is in the earlier audit's report `audit/semweb/owl-structural.md`, which this module does not own; no file of this module mentions erratum 9, so nothing was changed here.

Reviewer claims not followed: none.

Rows moved to full: none. The remaining 4 simplified rows (meaning of 6.1.1, 7.1-7.5, 8, 9) stay so because the document's meaning sentences are informal and the normative semantics is another document; the 1 omitted row (decidability and rolling-up claims of Section 11) is a theorem about reasoning, not syntax. Counts unchanged: 143 items, 134 full, 4 simplified, 4 parameter, 1 omitted; Lean 6,559 → 6,593 lines, 126 → 127 theorems and examples. No declaration renamed or deleted.

