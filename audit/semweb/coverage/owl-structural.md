# OWL 2 Web Ontology Language: Structural Specification and Functional-Style Syntax (Second Edition): Lean translation coverage

## Documents

- OWL 2 Web Ontology Language: Structural Specification and Functional-Style Syntax (Second Edition), W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-syntax/. Saved as `$DATA/semweb-audit-scratch/full/owl-structural/src/owl2-syntax.html` (text extract `owl2-syntax.txt`; the UML figures in `src/fig/`).
- OWL Errata wiki page, https://www.w3.org/2001/sw/wiki/OWL_Errata. Saved as `src/owl-errata.html` (text `errata.txt`). Entry 6 (Patel-Schneider, "Error/infelicity in syntactic constructs taking a set of arguments") concerns this document; the message it links is saved as `src/pps2014.html`.
- Scope: the whole document except the datatype details of Section 4 (Sections 4.1 to 4.8), which another agent covers. The datatype map is the parameter `DatatypeMapParam`.

Lean module: `Owl2Verify/SemWeb/Full/OwlStructuralFull.lean`, importing
`OwlStructuralFull/Syntax.lean` (abstract syntax, reserved vocabulary, grammar side conditions, structural equivalence),
`OwlStructuralFull/Restrictions.lean` (occurrences, arity, local restrictions, typing, imports, axiom closure, prefix expansion, canonical parsing),
`OwlStructuralFull/Global.lean` (Section 11 and the OWL 2 DL conditions of Section 3),
`OwlStructuralFull/Semantics.lean` (the meaning sentences of Sections 6 to 10 and the syntactic shortcuts),
`OwlStructuralFull/Parser.lean` (Section 2.2 tokenisation and the Appendix 13 grammar),
`OwlStructuralFull/Examples.lean` and `OwlStructuralFull/Examples11.lean` (the document's examples, the earlier audit's findings).
Namespace `Owl2Verify.SemWeb.Full.OwlStructuralFull`. The earlier fragment (`Owl2Verify/Section11.lean`, `Owl2Verify/SemWeb/OwlStructural.lean`) is not imported; its findings are re-stated against the new model.

## Summary

- 137 items in the inventory: 113 full, 15 simplified, 6 parameter, 3 omitted. "Full" for the meaning-related rows of Sections 6 to 10 means full against the prose reading of Limit 1.
- 4,483 lines of Lean in eight files; 69 theorems and examples (27 in the parts, 42 in the two example files); no `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `implemented_by`, `extern`. `#print axioms` on 26 main results shows only `propext`, `Classical.choice`, `Quot.sound`.
- The three most important limits:
  1. The meaning of each construct (Sections 6 to 10) is taken from the document's prose sentences, which the document itself calls informal (the normative semantics is the Direct Semantics). Data values, the datatype map, facets and literal values are parameters of the interpretation.
  2. The terminals borrowed from other specifications (RFC 3987 IRIs, BCP 47 language tags, SPARQL prefixed names and blank-node labels) are checked by the parameters in `LexicalParams`; the tokeniser approximates their character classes. Document retrieval (Section 3.2, 3.6) is a parameter. Import closures and graph closures are computed with fuel; every closure is checked to be closed before it is used, so a result is either correct (proved) or `none`.
  3. The Restriction on the Property Hierarchy (an order "exists") is a Prop with a checker that is proved sound but not complete: a valid order must be supplied. The forest test for anonymous individuals (leaf peeling) and the tree enumeration are not proved correct against a graph-theoretic definition. The claims that the restrictions ensure decidability (Section 11) are not proved.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2.1 | Structural specification by UML; associations are sets or lists ("ordered", "unordered") | `ClassExpression`, `DataRange`, `Axiom`, `Ontology` | full | Every argument is a `List`; whether it is a set or a list is decided by `structEq`, following the UML figures. |
| 2.1 | Structural equivalence of objects (sets compared as sets, lists as lists, atoms by equality) | `DataRange.structEq`, `ClassExpression.structEq`, `Annotation.structEq`, `Axiom.structEq`, `Ontology.structEq`, `setEqBy`, `listEqBy` | full | Checked on the document's four examples (`structEq_union_order`, `structEq_not_thing`, `structEq_duplicates`, `structEq_axiom_annotations`). |
| 2.1 | "the set of axioms of O" — duplicates removed, axioms compared up to structural equivalence | `Ontology.structEq` | full | Axiom sets compared with `setEqBy Axiom.structEq`. |
| 2.2 | BNF notation of the grammar | `Parser.lean` (one parser per nonterminal) | full | |
| 2.2 | Terminals: delimiters, whitespace, comments | `isDelimiter`, `isWhitespace`, `skipWsComment` | full | |
| 2.2 | Seven-step tokenisation procedure (longest match, delimiter rule, rejection) | `tokenizeChars`, `tokenize`, `lexOne` | simplified | Follows the steps; the regular terminals use approximate character classes (see Limits). The document's examples are checked (`tok_comment`, `tok_iri_hash`, `tok_greedy`, `tok_pref_space`, `tok_10abc`, `tok_typed`, `tok_lang`). |
| 2.3 | nonNegativeInteger, quotedString (escapes `\"` and `\\` only) | `Token.nat`, `lexQuoted` | full | |
| 2.3 | languageTag (BCP 47), nodeID (SPARQL BLANK_NODE_LABEL) | `LexicalParams.isLangTag`, `LexicalParams.isBlankNodeLabel` | parameter | External grammars. |
| 2.4 | IRIs (RFC 3987), full IRI vs abbreviated IRI | `IRI`, `LexicalParams.isAbsoluteIRI` | parameter | IRI well-formedness is a parameter; IRIs are strings compared by equality. |
| 2.4 | Table 2: standard prefix names | `table2`, `rdf`, `rdfs`, `xsd`, `owl` | full | |
| 2.4 | Reserved vocabulary: IRIs with a Table 2 prefix | `IRI.isReserved` | full | |
| 2.4 | Table 3: reserved vocabulary of OWL 2 with special treatment | `table3` | full | 58 entries, checked by `decide`. |
| 3 | Ontology structure (ontology IRI, version IRI, imports, annotations, axioms) | `Ontology` | full | |
| 3 | Conditions for an OWL 2 ontology (first list) | `Ontology.localOWL2OK`, `IsOWL2Ontology`, `isOWL2OntologyB` | full | |
| 3 | Conditions for an OWL 2 DL ontology (second list), including imported ontologies | `LocalDL`, `IsOWL2DLOntology` | full | Takes the readings record `Readings` for the ambiguous points of Section 11. |
| 3.1 | "If an ontology has a version IRI, it MUST also have an ontology IRI" | `Ontology.iriPresenceOK` | full | |
| 3.1 | Ontology IRI and version IRI must not be reserved | `Ontology.reservedIRIsOK` | full | |
| 3.2 | Ontology documents, located by an IRI, retrieved by a protocol | `OntologyDocument`, `Store` | parameter | Retrieval is a parameter `Store : IRI → Option Ontology`. |
| 3.3 | Versioning: which ontology SHOULD be accessible via which IRI | `shouldBeAccessibleVia` | simplified | The "current version" judgement is a Boolean argument. |
| 3.3 | Different ontologies SHOULD NOT share an ontology/version IRI | `namingConventionsOK` | full | |
| 3.4 | Directly imports, imports (transitive closure), import closure | `directlyImports`, `Imports`, `InImportClosure`, `importIRIs`, `importClosure` | full | Prop definitions plus a fuel-bounded computation. |
| 3.4 | Import by ontology IRI or version IRI; "MUST be accessible" | `importsResolvable` | full | |
| 3.4 | Import closure SHOULD NOT contain different versions of one ontology | `importClosureShouldOK` | full | |
| 3.4 | Axiom closure: union of axioms of the import closure, anonymous individuals standardised apart | `axiomClosure`, `standardizeApart`, `Axiom.mapAnon`, `freshNodeID` | simplified | Renaming by appending a per-ontology counter to the node ID; freshness relative to other node IDs is not proved. |
| 3.5 | Ontology annotations | `Ontology.ontologyAnnotations` | full | |
| 3.6 | Canonical parsing (collect documents, follow imports, gather declarations, populate) | `ParsingSyntax`, `cpCollect`, `cpReachable`, `cpAllDecl`, `resultStore`, `canonicalParse` | simplified | Concrete syntax, retrieval and the "populate" step are parameters of `ParsingSyntax`; fuel-bounded. Cyclic imports are handled by the visited list. |
| 3.6 | Handling of redirections, alternative locations | — | omitted | Network behaviour. |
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
| 5.6 | Anonymous individuals are local to the ontology | `standardizeApart` | simplified | See 3.4. |
| 5.7 | Literals: lexical form and datatype | `Literal` | full | |
| 5.7 | Abbreviations "abc" and "abc"@lang as rdf:PlainLiteral | `LiteralSyntax`, `LiteralSyntax.toLiteral` | full | Checked on the document's examples. |
| 5.7 | Lexical form MUST be in the lexical space of the datatype | `Literal.lexicalOK` | parameter | Uses `DatatypeMapParam.inLexicalSpace`. |
| 5.7 | Literals structurally equivalent iff same lexical form and datatype | `Literal` (derived equality) | full | Example "1" vs "+1" checked. |
| 5.8 | Declaration axioms | `Axiom.Declaration` | full | |
| 5.8.1 | Typing constraints: the set of declared entities, Table 5 implicit declarations | `declaredEntities`, `table5`, `declaredAs` | full | |
| 5.8.1 | Property typing constraints (object/data/annotation property punning forbidden) | `typingConstraints` | full | |
| 5.8.1 | Class/datatype punning forbidden | `typingConstraints` | full | |
| 5.8.1 | Typing constraints for each kind of occurrence (OPE in an object position is declared as object property, etc.) | `typingConstraints`, `Axiom.localOPEs`, `Axiom.localDPEs` | full | Checked on positive and negative cases (`typing_examples`). |
| 5.8.2 | Declaration consistency: each IRI used with a type is declared | `consistentDeclarations` | full | The a:Petre / a:Peter example checked. Applied to the axioms of O (see Observations). |
| 5.9 | Metamodeling (punning), informative | `typing_examples` | full | Informative; shown allowed by the typing constraints. |
| 6.1 | Object property expressions; ObjectInverseOf of a named property only | `ObjectPropertyExpression` | full | Double inverse rejected by the parser (`parse_no_double_inverse`). |
| 6.1.1 | Meaning of ObjectInverseOf | `Interp.ope`, `Interp.ope_INV`, `inverse_assertion` | simplified | Prose meaning (Limit 1). |
| 6.2 | Data property expressions are data properties | `DataPropertyExpression` | full | |
| 7 | Data ranges and their arity; the arity of every data range of the document is 1 | `DataRange`, `DataRange.arity`, `DataRange.arity_eq_one` | full | Proved for every grammatical data range. |
| 7.1 | DataIntersectionOf: at least two, same arity | `DataRange.DataIntersectionOf`, `DataRange.grammarOK`, `DataRange.sameArityOK` | full | |
| 7.2 | DataUnionOf: at least two, same arity | `DataRange.DataUnionOf`, `DataRange.grammarOK`, `DataRange.sameArityOK` | full | |
| 7.3 | DataComplementOf | `DataRange.DataComplementOf` | full | |
| 7.4 | DataOneOf: at least one literal | `DataRange.DataOneOf`, `DataRange.grammarOK` | full | |
| 7.5 | DatatypeRestriction: datatype, at least one facet-value pair | `DataRange.DatatypeRestriction`, `DataRange.grammarOK` | full | |
| 7.5 | Facets MUST be in the facet space of the datatype | `DataRange.facetsOK` | parameter | Uses `DatatypeMapParam.inFacetSpace`. |
| 7.1-7.5 | Meaning of data ranges | `DataRange.sem` | simplified | Prose meaning; complement relative to tuples of matching arity. |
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
| 8 | Meaning of class expressions | `ClassExpression.sem` | simplified | Prose meaning (Limit 1). |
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
| 9 | Meaning of axioms | `Axiom.sat`, `EntailsProse` | simplified | Prose meaning (Limit 1). |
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
| 11.2 | Restriction on the property hierarchy (strict order exists with three conditions) | `ChainOK`, `PropertyHierarchyOK`, `hierarchyCertificateB`, `hierarchyCertificate_sound` | simplified | Prop definition is literal; the checker needs a supplied order and is proved sound only. The three examples are proved (`aunt_hierarchy`, `cyclic_hierarchy`, `sibling_hierarchy`). |
| 11.2 | Anonymous individuals: not in SameIndividual, DifferentIndividuals, negative assertions; not in ObjectOneOf, ObjectHasValue | `anonAxiomTypesOK`, `anonClassExpressionsOK` | full | |
| 11.2 | Anonymous individual graph is a forest | `anonVertices`, `anonEdges`, `peel`, `anonForest` | simplified | Leaf peeling, not proved equivalent to the definition of a forest. |
| 11.2 | At most one assertion per edge; each tree has a suitable root | `anonPairsOK`, `anonTrees`, `component`, `anonRootOK`, `AnonCond3Reading` | simplified | Components by fuel-bounded search, not proved. Both readings of the third condition defined (`francis_readings`). |
| 11.2 | Global restrictions together | `GlobalRestrictions`, `Readings` | full | |
| 11 | "These restrictions ensure ... decidability", "can be transformed to an equivalent ontology without anonymous individuals" | — | omitted | Claims about reasoning; see Stated claims. |
| 12 | Internet media type, file extension, Macintosh file type | — | omitted | Registration information, nothing to formalise. |
| 13.1 | General definitions of the grammar (terminals, IRI, ontologyDocument, prefixes) | `Token`, `pIRI`, `pNodeID`, `pLiteral`, `pNat`, `parseOntologyDocument` | simplified | Terminal regular expressions approximated (Limit 2). |
| 13.2 | Grammar productions for entities, literals, expressions | `pEntity`, `pOPE`, `pIndividual`, `pDataRange`, `pClassExpression`, `pAnnotation`, `pAnnotationValue`, `pAnnotationSubject` | full | One alternative per production; fuel = token count. |
| 13.2 | Grammar productions for axioms | `pAxiom` | full | All 37 axiom productions. |
| 13.2 | Grammar productions for ontologies and imports | `pOntology` | full | |
| 13 | Minimum argument counts in the grammar ({ X } after X, etc.) | `DataRange.grammarOK`, `ClassExpression.grammarOK`, `Axiom.grammarOK`, `Ontology.grammarOK` | simplified | Enforced as a separate check, not by the parser (the parser accepts zero or more and leaves counts to `grammarOK`). |
| 2.1, 5.8 | UML figures: which associations are ordered or unordered, multiplicities | `structEq` functions, `grammarOK` functions | simplified | Read from the figures; HasKey and DataSomeValuesFrom property lists treated as the figures state. |

## Validation

- The document's examples, checked by `decide` (kernel evaluation; `decide +kernel` for the two longer parse checks): the four structural-equivalence examples of Section 2.1 and the annotated-axiom example of Section 9; literals "1" vs "+1"; the literal abbreviations of 5.7; all seven tokenisation examples of Section 2.2; the Section 3.7 example document parsed into the expected ontology (abbreviated IRI `:Child` expanded, `owl:` and `rdfs:` used undeclared); redeclaring `owl:` rejected; `ObjectInverseOf( ObjectInverseOf( a:p ) )` rejected; the declaration-consistency example of 5.8.2 (a:Petre / a:Peter); typing positives and negatives; the arity example of 7.1; HasKey with no keys; the SSN datatype definition and two violations of 9.4.
- Section 11 examples, proved: the hasUncle simplicity example (`uncle_simple`, through the proved decision procedure); the SSN/TIN/TaxNumber datatype order and its cyclic extension (`tax_order`); the three property hierarchy examples (`aunt_hierarchy` via the proved-sound checker, `cyclic_hierarchy` by a hand proof that follows the document's argument, `sibling_hierarchy`); the Francis example and both negative anonymous-individual examples.
- Prose entailments proved: SameIndividual( a:Meg a:Megan ) (8.3.2) and the inverse property assertion (6.1.1).
- Structural facts proved: every grammatical data range has arity 1 (`DataRange.arity_eq_one`); every class-expression and axiom shortcut of Sections 8 and 9 preserves meaning (`ClassExpression.shortcut_sound`, `Axiom.shortcut_sound`); axiom annotations do not change meaning (`Axiom.sat_withAnnotations`); `arrowEdges` meets the five conditions and is the least such relation; the datatype order exists iff the definitions are acyclic.
- Earlier findings re-stated against the full model: OWLSTRUCT-1 (`equiv_readings`: with `EquivalentObjectProperties( r s t )`, `TransitiveObjectProperty( t )`, `FunctionalObjectProperty( r )` the simple-role restriction passes under the literal text, fails under the pairwise reading, and `equiv_r_transitive` proves r is transitive in every model); OWLSTRUCT-4 (`francis_readings`: the literal third condition rejects the document's own Francis example).
- `#print axioms` on 26 main results (scratch file `scratch/Axioms.lean`): only `propext`, `Classical.choice`, `Quot.sound`.

## Stated claims not proved

- Section 11: the restrictions "are necessary in order to guarantee decidability of the basic reasoning problems for OWL 2 DL", and the datatype restriction "is necessary to ensure validity of Theorem DS1" (Direct Semantics; refuted as stated by the Direct Semantics agent and the earlier audit).
- Section 11.2: "each OWL 2 DL ontology with anonymous individuals can be transformed to an equivalent ontology without anonymous individuals" (rolling-up).
- Section 11.2: the forest condition is decided by leaf peeling; this test is not proved equal to "it should be possible to partition F into zero or more disjoint undirected trees".
- Section 3.4: anonymous individuals renamed apart do not clash (freshness of `freshNodeID`).
- Section 2.2: the tokeniser is not proved to implement the longest-match rule for every input; it is checked on the document's examples.
- Completeness of `hierarchyCertificateB` (that a valid order always yields a passing certificate of the order's closure).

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
10. **Section 5.8.2 / 5.8.1: which axioms are checked.** Declaration consistency speaks of "the axiom closure of O" while 5.8.1's typing constraints speak of "Ax"; ontology annotations are outside Ax, so their annotation properties are not typing-checked. Choice: axioms only. Minor.
11. **Section 9.4: scope of "MUST NOT occur in datatype restrictions or literals".** Not stated whether this ranges over the ontology or its axiom closure. Choice: the axiom closure Ax. Minor.
12. **Section 11.2 anonymous individual graph.** "contains an (undirected) edge ... for each assertion" suggests a multigraph; the second condition then forbids parallel edges, which the forest condition would already reject in a multigraph. Choice: simple graph for the forest test so that the second condition is not redundant. Minor.
13. **Section 8.4: n-ary data property restrictions.** Data ranges of arity n ≥ 2 do not exist in this document ("the arity of a datatype must be one", Figure caption; all constructors preserve arity), so DataSomeValuesFrom with two or more properties can never be well-formed (`arity_examples`). Intended as a hook for extensions; noted only.
14. **Section 9.3.2 editorial.** EquivalentDataProperties "can be seen as a syntactic shortcut for the following axiom" followed by two axioms. Editorial.
15. **UML figure vs text.** The UML figure for data property restrictions (`fig/C_datamodal`) labels the literal attribute "lexicalValue : String"; the text (5.7) uses "lexical form". Editorial.
16. **Section 8.2.1 proviso.** "Provided that OPE is simple" for the ObjectSomeValuesFrom shortcut is not needed for the meaning (`ClassExpression.shortcut_sound` holds for every OPE); it only keeps the shortcut inside OWL 2 DL. Noted only.
