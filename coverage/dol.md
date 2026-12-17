# Distributed Ontology, Model and Specification Language (DOL) 1.0: Lean translation coverage

## Documents

- The Distributed Ontology, Modeling, and Specification Language (DOL), Version 1.0, OMG document formal/18-09-02, release date October 2018, 209 pages. Landing page https://www.omg.org/spec/DOL/ ; PDF https://www.omg.org/spec/DOL/1.0/PDF (official OMG copy, downloaded 11 December 2026).
- Saved as `<scratch>/full/dol/src/DOL-1.0.pdf` (text extraction `DOL-1.0.txt` next to it; the OMG landing page as `index.html`).
- No other LeanSemanticWeb module is imported and no definitions were copied from other modules.

## Summary

- Normative items: 163 (rows of the table below).
- full: 134; simplified: 3; parameter: 20; omitted: 2; informative: 4.
- Lean: 17 files, 6,158 lines (`LeanSemanticWeb/Specs/Dol.lean` and `LeanSemanticWeb/Specs/Dol/*.lean`, largest part 716 lines).
- 102 theorems, no separate `example` blocks; no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`. The theorems use at most `propext`, `Classical.choice`, `Quot.sound`.
- Approach: the semantics of clause 10 is a set of partial functions (`Option`) over an arbitrary heterogeneous logical environment (`HetLogicEnv`, institutions as Lean structures with all laws), with the logic-specific functions of 10.3 (`semBasic`, `makeMorphism`, `sameName`, `relativize`, `theoryOfCorrespondences`, module extraction, colimits, ...) as parameters (`HetParams`) carrying the properties the text requires. Definedness conditions ("the semantics is only defined if ...") are returned as a separate `Prop`. What the document hands to other standards (RFC 3987 IRIs, XML names, the Unicode letter classes, the XMI mapping, RFC 5147 fragments) enters as explicit arguments. Propositional logic (Definition 3) is built as an inclusive institution with every law proved, and is used for the annex M checks.
- Three most important limits:
  1. Only propositional logic is instantiated, over a fixed finite universe of symbols. Common Logic (Definition 4), OWL 2, RDF and the other logics of the annexes are not translated; all logic-specific operations (module extraction, colimits, alignment bridge theories, relativization) are parameters, so constructs that rely on them (extract, combine, alignments) are translated but not exercised on a real logic.
  2. The annex M checks are made at the level of the propositional institution (valuations, truth tables) on the axioms as printed; the full semantic functions of clause 10 are not run on the parsed annex documents (the kernel cannot evaluate them in reasonable time).
  3. The whole textual syntax is printed and parsed, but where the grammar is ambiguous (Observations 17, 21 and 32) the parser returns one reading by a stated choice; the MOF metamodel (9.2) is not translated, the XMI mapping is an argument, the ten reasoning levels of 2.6 are not separate predicates, and whether every translation between logics is explicit (2.5) is not checked.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1, 3, 5-8 | Scope, normative references, symbols, additional information, use cases, design overview | - | informative | Not normative definitions; use cases are informative. |
| 2.1 | General | - | informative | Introductory. |
| 2.2 | OMS language conformance, conditions 1-3 | `OMSLanguageConformance`, `.Conforms` | parameter | SMOF/EBNF specification, NativeDocument declaration, existence of a serialization are assertions. |
| 2.2 | Logical language aspect: each profile an institution, mapping from abstract syntax | `LogicalAspect` | full | |
| 2.2 | Structuring language aspect mapped "in a semantics-preserving way" | `OMSLanguageConformance.structuringPreserved` | parameter | |
| 2.2 | Annotation aspect: no impact on semantics, provides comments | `AnnotationAspect` | full | |
| 2.2 | IRI conformance levels (full IRI, no mandatory IRIs) | `IRIConformance`, `.rank` | full | |
| 2.2 | Machine-processable description required | `OMSLanguageConformance.description` | parameter | |
| 2.2.1 | Logic translation is an institution morphism or comorphism | `LogicTranslation` | full | |
| 2.2.1 | Language translation: Figure 2.1 commutes | `LangTransCommutes`, `LangTransCommutesMor`, `LangTransConforms` | full | Comorphism and morphism cases; for a morphism the sentences are compared backwards along α (Observation 25). |
| 2.2.1 | Translations preserve structuring semantics; should preserve comments | `PreservesStructuring`, `PreservesComments`, `preservesComments_copy`, `preservesComments_drop` | full | Structuring semantics preserved up to the logic translation's effect on structured semantics; every comment of a source sentence or symbol attached to at least one of the target items translating it. |
| 2.3 | XMI, XML, RDF, Text, Standoff conformance conditions | `SerializationLevel`, `SerializationClaims.holds` | parameter | The individual conditions concern schemas and media types. See Observation 20. |
| 2.3 | CURIE conformance levels | `PrefixedCurieDecl`, `PrefixedCurieConforms`, `NonPrefixedOnlyP`, `prefixed_curie_sep`, `CurieConformance` | parameter | Declared separator character and optional no-prefix CURIEs; the CURIE grammar over NR11 and NR15 as arguments (`Rfc3987`, `XmlNames`). Observation 26. |
| 2.4 | HTTP IRI for each language/logic/serialization | `isHttpIRI`, `propLogic_iri_http` | full | |
| 2.4 | Dereferenceable description, registration (annex A) | `DescriptionClaims` | parameter | |
| 2.5 | Document well-formed according to the grammar | `DocumentConformsText`, `parseLibraryFull`, `pItemsFull`, `DOLLibrary.wfDefs`, `OMS.wf`, `OMSDefinition.wf`, `libEx_parses` | full | The whole grammar of clause 9 (all definitions, separators, path exclusions) plus the abstract-syntax restrictions; where the grammar is ambiguous the parser takes the choices of Observations 17 and 32. |
| 2.5 | Logic of each OMS explicit | `Document.logicExplicit`, `engine_logic_explicit` | simplified | "Any translation employed between two logics" explicit: not checked. |
| 2.6 | Conformant parser and printer | `XMIMapping`, `ConformantParser`, `ConformantPrinter`, `parseLibraryFull`, `DOLLibrary.print`, `parseLibraryFull_conformant`, `PrintParseRoundTrip` | parameter | "DOL abstract syntax means an XMI document that conforms to the DOL metamodel": the XMI mapping (OMG XMI over the MOF metamodel) is the argument `XMIMapping`; both notions are stated for the whole textual syntax, and `parseLibraryFull` is conformant for the abstract syntax itself. |
| 2.6 | Static analyzer (simple, full) | `SimpleAnalyzer`, `FullAnalyzer`, `OMS.usesNetwork`, `semOMS_fullAnalyzer`, `FullAnalyzer.simple` | full | An analyzer agrees with the logic and signature computed by `semOMS`, on all OMS (full) or on OMS without networks (simple). |
| 2.6 | Reasoning capabilities (ten levels) | `ReasoningCapability`, `FullReasoner`, `DocDefined` | simplified | Only "full DOL reasoning" is a formal predicate. |
| 2.6 | Strip DOL annotations; expand CURIEs on request | `stripText`, `stripXml`, `TextComments`, `XNode`, `inject_strip`, `strip_keeps_comment`, `expandAll` | parameter | Identifier comments (text serializations, comment syntax of the OMS language as argument) and `owl:sameAs`/`dol:id` fields (XML serializations, NR4) are removed; CURIE expansion as before. |
| 4.3 | Model-conservative extension | `ModelConservative` | full | |
| 4.3 | Consequence-conservative extension | `ConsequenceConservative`, `modelConservative_consequenceConservative` | full | |
| 4.3 | Monomorphic extension | `Monomorphic`, `monomorphic_modelConservative` | full | |
| 4.3 | Definitional extension | `Definitional`, `definitional_iff`, `definitional_monomorphic` | full | |
| 4.3 | Weakly definitional extension | `WeaklyDefinitional` | full | |
| 4.3 | Implied extension | `Implied`, `implied_iff` | full | |
| 4.3 | Satisfiable / consistent OMS | `Satisfiable`, `Consistent`, `satisfiable_consistent` | full | |
| 9.2 | MOF metaclasses, SMOF metamodel | - | omitted | The abstract syntax is taken from the EBNF of 9.x and annex K. |
| 9.3.1 | Document, DOLLibrary, NativeDocument, LibraryItem, LibraryImport, Definition | `Document`, `DOLLibrary`, `NativeDocument`, `LibraryItem`, `Definition` | full | |
| 9.3.1 | Qualifications (language, logic, serialization) | `Qualification` | full | |
| 9.3.1 | PrefixMap, PrefixBinding, Separators | `PrefixMap`, `PrefixBinding`, `Separators` | full | |
| 9.3.2 | Concrete syntax of documents | `parseLibraryFull`, `pItemsFull`, `pBindingsFull`, `DOLLibrary.print`, `LibraryItem.print`, `PrefixBinding.print`, `libEx_parses` | full | All library items (imports, qualifications, OMS, network and mapping definitions) and `separators` in prefix bindings are printed and parsed. |
| 9.4.1 | Network, NetworkElement, ExcludedElement, NetworkDefinition | `Network`, `NetworkElement`, `ExcludedElement`, `NetworkDefinition` | full | |
| 9.4.2 | Concrete syntax of networks | `Network.print`, `NetworkDefinition.print`, `pNetwork`, `pExcluded`, `pNetworkDef`, `libEx_network` | full | Network definitions with conservativity, `Id :` elements and path exclusions `IRI -> IRI`, printed and parsed. |
| 9.5.1 | OMS alternatives (closure, translation, reduction, extraction, approximation, filtering, union, extension, qualified, combination, group) | `OMS` | full | Group OMS is the inner OMS. |
| 9.5.1 | BasicOMS, ClosableOMS, ExtendingOMS, RelativeClosureOMS, ClosureType, RemovalKind | `BasicOMS`, `ClosableOMS`, `ExtendingOMS`, `ClosureType`, `RemovalKind` | full | `closed-world` is `minimize` (annex K). |
| 9.5.1 | Conservativity strengths; mapping of concrete annotations to abstract values | `ConservativityStrength`, `ConsAnnot`, `.toAbstract`, `.isConservative`, `.isStrength` | full | |
| 9.5.1 | Restrictions: OMS references not closable in extensions, symbol mapped at most once, confidence in [0,1] | `ExtendingOMS.okInExtension`, `symbolMapNoDouble`, `Correspondence.confOk`, `OMS.wf` | full | The restrictions of 9.5.1 as well-formedness predicates on the abstract syntax, as the text states them (conditions on syntax trees, not types). |
| 9.5.1 | OMSDefinition, OMS keywords | `OMSDefinition`, `OMSKeyword` | full | |
| 9.5.2 | OMS concrete grammar | `pOMS`, `pExtending`, `pClosable`, `OMS.print` | full | `BasicOMS ::= <language and serialization specific>` leaves the end of an unbraced basic OMS open: it runs to `end`/`then` (Observation 21); `{...}` read as group first (Observation 22). |
| 9.5.2 | Precedence list and associativity; mixing same-level operators is a parse error | `OMS.level`, `OMS.wrapL`, `OMS.wrapR`, `pOMS.pPostRest`, `parse_and_then`, `parse_mixed_error`, `parse_hide_hide`, `print_mixed` | full | |
| 9.5.2 | Conservativity keywords | `ConsAnnot.keyword`, `consOfWord` | full | |
| 9.5.2 | Approximation `keep` forms | `pOMS.pOne` | full | `keep LogicRef` alone cannot be told from `keep Symbol`; read as interface signature (Observation 23). |
| 9.6.1 | InterpretationDefinition, InterpretationKeyword, Refinement (all forms) | `InterpretationDefinition`, `InterpKeyword`, `Refinement` | full | |
| 9.6.1 | EntailmentType, EquivalenceType, ConsExtDefinition | `EntailmentType`, `EquivalenceType`, `ConsExtDefinition` | full | |
| 9.6.1 | Alignments: cardinality, semantics, correspondences, relations, confidence | `AlignmentDefinition`, `AlignmentCardinality`, `AlignmentSemantics`, `Correspondence`, `Relation`, `StdRelation`, `Confidence` | full | Confidence as a decimal `num / 10^scale`. |
| 9.6.1 | MappingDefinition | `MappingDefinition` | full | |
| 9.6.1 | Interpretation symbol map covers all source symbols; mapping twice is an error | `InterpretationDefinition.wf`, `symbolMapNoDouble`, `SymbolMapCovers`, `InterpretationDefinition.mapOK` | full | Coverage: every symbol of the source signature is the source of a map item; mapping twice is rejected. |
| 9.6.2 | Concrete syntax of mappings and alignments | `MappingDefinition.print`, `pMappingDef`, `pRefinement`, `pCorrs`, `Correspondence.print`, `alignEx_print`, `alignEx_roundtrip`, `interpEx_roundtrip`, `refEx_roundtrip`, `entEx_roundtrip`, `equivEx_roundtrip`, `consExtEx_roundtrip` | full | Interpretations, refinements, entailments, equivalences, conservative extensions and alignments (cardinalities, relations, confidences, blocks, identifiers, assumptions), printed and parsed; ambiguities resolved as in Observations 17 and 32; round trips on examples of each kind. |
| 9.7.1 | IRIs (NR11), absolute IRIs | `Rfc3987`, `isIRIText`, `IRI.wellFormedP`, `IRI`, `isAbsoluteIRI` | parameter | Full IRIs must match the `IRI` production of NR11, an explicit argument (`Rfc3987.isIRI`); relative IRIs are not admitted. `isAbsoluteIRI` remains the scheme check used by the parser. |
| 9.7.2 | CURIE grammar, prefix maps, later bindings win, default separators | `expandCurie`, `PrefixMap.lookup`, `PrefixMap.separators`, `PrefixMap.wellFormed`, `curie_example`, `prefix_later_wins` | full | |
| 9.7.2 | CURIEs without prefix, default prefix | `curie_noPrefix_default`, `GEnv.resolve` | full | |
| 9.7.2 | Mereology example prefixes | `mereologyPrefixes` | full | |
| 9.7.3 | Algorithm mapping identifiers in basic OMS to IRIs (as printed) | `iriOfIdLiteral`, `iriOfIdLiteral_ignores_library` | full | Observation 1. |
| 9.7.3 | Same algorithm as intended (error only when no prefix map binds) | `iriOfId`, `iriOfId_example`, `iriOfId_noPrefix` | full | The printed algorithm (`iriOfIdLiteral`) and the intended one (`iriOfId`) are both translated; Observation 1 proves the difference. |
| 9.7.4 | Concrete syntax of IRIs and CURIEs | `isReference`, `isRefWithoutComma`, `curieReadings`, `isCURIE`, `isIRIText`, `curie_two_readings`, `curie_keyword`, `wordIRI` | parameter | The grammar of 9.7.4 over NR11 (`ipath-*`, `iquery`, `ifragment`) and NR15 (`NCName`) as arguments, with the keyword restriction for no-prefix CURIEs; the parser's `wordIRI` splits at the first `:`, one of the readings the grammar allows (Observation 28). |
| 9.8 | Letters, digits, Id, NCName | `UcsClasses`, `UcsClasses.isId`, `UcsClasses.isLetterOrDigit`, `XmlNames`, `isNCNameP`, `isLetter`, `isNCName` | parameter | `Letter`/`LetterOrDigit` from the character standard NR17 and `NCName` from NR15 as arguments; the ASCII versions remain for the parser (Observation 27). |
| 9.8.1.1 | Keywords table, lowercase | `keywords`, `isKeyword`, `keywords_lowercase` | full | Observation 18. |
| 9.8.1.2 | Key signs table, Basic Latin substitutes, not identifiers | `keySigns`, `keySignsLatin`, `isKeySign`, `keyword_not_curie` | full | |
| 9.9 | Integration of serializations of conforming languages | `XNode.injectedId`, `XNode.idFields`, `TextComments.idComment`, `TextComments.idOf`, `injectText`, `standoffSchemeOK`, `FragmentScheme`, `rfc5147Line`, `standoff_example` | parameter | XML: the three identifier fields and both syntax errors; text: the `%(I)%` comment after (or before) the element; standoff: NR12 or NR13 by serialization. NR11, the XML serialization and the comment syntax of the OMS language are arguments. |
| 10.1 | General | - | informative | Introductory. |
| 10.2 | Definition 1 satisfaction system | `SatSystem` | full | |
| 10.2 | Definition 2 institution (signature category, sentence functor, realization functor, satisfaction condition) | `Institution` | full | Realization categories with identities, composition and laws. |
| 10.2 | Definition 3 propositional logic | `PL`, `PForm` | simplified | Signatures are subsets of a fixed finite universe; morphisms normalised to the identity outside the source; realization morphisms are pointwise implications (the text does not define them). All laws and the satisfaction condition are proved. |
| 10.2 | Definition 4 Common Logic | - | omitted | not reached. |
| 10.2 | Definition 5 theory; models, consequence | `Institution.Theory`, `models`, `entails`, `consistent`, `closure`, `classEntails` | full | |
| 10.2 | Definition 6 theory morphism | `IsTheoryMor`, `sub_closure` | full | |
| 10.2 | Definition 7 institution comorphism | `Comorphism`, `Comorphism.id`, `Comorphism.comp` | full | |
| 10.2 | Comorphism properties: faithful, model-expansive, (weakly) exact, subinstitution, inclusion | `Faithful`, `ModelExpansive`, `WeakAmalg`, `WeaklyExact`, `Exact`, `Subinstitution`, `IsInclusion` | full | |
| 10.2 | "each subinstitution comorphism is model-expansive and each model-expansive comorphism is also faithful" | `subinstitution_modelExpansive`, `modelExpansive_faithful` | full | Proved. |
| 10.2 | Definition 8 institution of theories I^th | `Institution.th` | full | All laws proved. |
| 10.2 | Definition 9 theoroidal comorphism | `TheoroidalComorphism` | full | |
| 10.2 | Definition 10 institution morphism | `InstMorphism`, `.id`, `.comp` | full | |
| 10.2 | Definition 11 networks of signatures, compatible families, (weak) amalgamation, colimits | `SigNetwork`, `Compatible`, `Cocone`, `IsAmalgamation`, `WeaklyAmalgamable`, `Amalgamable`, `IsColimit`, `amalgamation_compatible`, `AdmitsWeakAmalgamation` | full | |
| 10.2 | Order on realizations; minimal, maximal, initial, terminal; isomorphism | `Le`, `IsMinimal`, `IsMaximal`, `IsInitial`, `IsTerminal`, `Iso` | full | |
| 10.3 | Heterogeneous logical environment (languages, logics, translations, defaults, supports, default logic/serialization, names) | `HetLogicEnv` | full | |
| 10.3 | Definition 12 inclusive category | `Inclusive` (incl, inclMor, laws, empty) | full | |
| 10.3 | Definition 13 weakly inclusive institution: intersections, unions, sentence inclusions injective | `Inclusive.inter`, `.union`, `.senIncl_inj` | full | |
| 10.3 | Definition 14 inclusive category with symbols | `Inclusive.Sym`, `.syms`, `.symMap`, `.symMap_faithful` | full | |
| 10.3 | Signature differences | `Inclusive.diff`, `.diff_sub`, `.diff_disj`, `.diff_greatest` | full | |
| 10.3 | Decidability of signature equality and inclusion | `Inclusive.decSig`, `.decIncl`, `InclusiveCore`, `InclusiveCore.toInclusive`, `Inclusive.toCore`, `Inclusive.dec_unique` | full | The text's requirements without decidability are `InclusiveCore`; decidability is supplied classically, so every such institution is an `Inclusive` one and the extra fields carry no information. |
| 10.3 | semBasic, with Σ ⊆ Σ' | `HetParams.semBasic`, `BasicRes` | parameter | |
| 10.3 | makeMorphism_I | `HetParams.makeMorphism`, `makeMorphism2` | parameter | With the properties of 10.3.3.14. |
| 10.3 | sameName_I | `HetParams.sameName` | parameter | Observation 19. |
| 10.3 | relativize_I, theoryOfCorrespondences | `HetParams.relativize`, `theoryOfCorrespondences`, `CorrTheory` | parameter | |
| 10.3 | Model-level and theory-level semantics, Inst/Sig/Real/Th | `OMSSem`, `OMSSem.ofTheory`, `classOf`, `OMSSem.Compatible` | full | |
| 10.3 | OMS graphs: node labels, import and theorem links, heterogeneous morphisms | `NodeLabel`, `Edge`, `EdgeKind`, `HetMor`, `CoMor`, `Graph` | full | |
| 10.3 | Global environment Γ, Γ[IRI ↦ S], Γ∅, Γ.{prefix}, Γ.{current} | `GEnv`, `GEnv.set`, `GEnv.empty`, `withPrefix`, `withCurrent` | full | |
| 10.3 | Union of global environments (disjointness) | `GEnv.union`, `union_get_left`, `union_shared_prefix` | full | Observation 2. |
| 10.3 | semNative | `HetParams.semNative` | parameter | |
| 10.3 | postfixLogicIRI | `postfixLogicIRI` | full | |
| 10.3.1 | Semantics of native documents | `semNativeDoc` | full | |
| 10.3.1 | Semantics of documents | `semDocument`, `DocDefined` | full | |
| 10.3.1.1 | Libraries | `semDocument` | full | |
| 10.3.1.2 | Lists of library items | `semDocument` | full | |
| 10.3.1.3 | Library items, library import via dereferencing | `semDocument`, `HetParams.fetch`, `semDefinition`, `semDocument_succ`, `semDocument_mono`, `DocDefined` | full | Import depth is quantified in `DocDefined`; more depth never changes a defined result, so only infinite import chains (which have no semantics) are excluded. |
| 10.3.1.4 | List of qualifications | `semQuals` | full | |
| 10.3.1.5 | Qualifications | `semQual`, `GEnv.langOf`, `logicOf`, `serOf` | full | |
| 10.3.2 | insert, removeElement, removePaths, addImports | `netInsert`, `removeElement`, `removePaths`, `addImports`, `reachFrom` | full | Lookup by bare and postfixed IRI, where the text stores OMS definitions under the postfixed IRI (Observation 16). |
| 10.3.2.1 | Network definitions with conservativity | `semNetDef`, `netConsOK` | full | |
| 10.3.2.2 | Networks | `semNetwork` | full | |
| 10.3.2.3 | Sets of network elements | `semNetElements` | full | |
| 10.3.2.4 | Network elements | `semNetElement` | full | |
| 10.3.2.5 | Sets of excluded elements | `semNetwork` | full | |
| 10.3.2.6 | Excluded elements | `semExcluded` | full | |
| 10.3.3.1 | Basic OMS | `semBasicG` | full | |
| 10.3.3.2 | Basic OMS in a local environment | `semBasicL` | full | Printed M' = {M ∈ M ...} mixes Σ- and Σ'-realizations; read as M\|Σ ∈ M (Observation 29). |Σ ∈ M. |
| 10.3.3.3 | Closable OMS / references | `semRefG`, `semClosableG` | full | Edge "inclusion of Σ in Σ'" from the referenced node is ill-typed as printed; identity link from the stored node (Observation 14). |
| 10.3.3.4 | Closable OMS in a local environment | `semRefL`, `semClosableL` | full | |
| 10.3.3.5 | ExtendingOMS, relative closures | `semExtendingG`, `closureSel` | full | |
| 10.3.3.6 | ExtendingOMS in a local environment | `semExtendingL` | full | |
| 10.3.3.7 | ClosureOMS (Σclosure, Σvar, Σfixed) | `semOMS` (closure), `minimize_p`, `minimize_not_pq` | full | |
| 10.3.3.7 | TranslationOMS | `semOMS` (translation) | full | Domain checked against Inst(O.oms), not Γ.logic; printed result "(Σ'', ...)" typo (Observation 13). |
| 10.3.3.7 | ReductionOMS | `semOMS` (reduction) | full | Observation 4. |
| 10.3.3.7 | ExtractionOMS | `semOMS` (extraction) | full | |
| 10.3.3.7 | ApproximationOMS | `semOMS` (approximation) | full | Edge label direction and "∩ Sen(Sig(O.oms))" read as Sen(Φ(Σ)) (Observation 12). |
| 10.3.3.7 | FilteringOMS | `semOMS` (filtering) | full | Observation 3. |
| 10.3.3.7 | UnionOMS with conservativity | `semOMS` (union) | full | |
| 10.3.3.7 | ExtensionOMS | `semOMS` (extension) | full | No node or link of its own (Observation 8). |
| 10.3.3.7 | QualifiedOMS | `semOMS` (qualified) | full | Prose and formula disagree; context restored per prose (Observation 15). |
| 10.3.3.7 | CombinationOMS (colimit) | `semOMS` (combination), `HetParams.colimit`, `colimTh` | parameter | Colimit chosen by the environment. |
| 10.3.3.8 | CircClosure | `semOMS` (closure) | full | |
| 10.3.3.9 | CircVar | `semOMS` (closure) | full | |
| 10.3.3.10 | OMS translations | `semOMS` (translation) | full | |
| 10.3.3.11 | OMS language translations (named, default) | `semLangTrans`, `semLangTransSeq`, `castComor` | full | |
| 10.3.3.12 | Reductions (remove: logic reduction and symbols; keep) | `semLogicRed`, `semLogicRedSeq`, `semOMS` | full | The reduction's language translation has type Morphism here; named translations are looked up as institution morphisms (Observation 30). |
| 10.3.3.13 | Sets of symbols (smallest sub-signature) | `semSymbolSet`, `IsSmallestSubsig`, `HetParams.subsigOf` | full | |
| 10.3.3.14 | Symbol maps (conditions 1-4) | `semSymbolMapItems`, `SymbolMapProps`, `SymbolMapFinal` | full | |
| 10.3.3.15 | Extractions (smallest depleting module) | `IsDepletingModule`, `IsSmallestDepletingModule`, `HetParams.depletingModule` | parameter | Properties stated; computation by the environment. |
| 10.3.3.16 | Approximations | `semOMS` (approximation) | full | See 10.3.3.7 (Observation 12). |
| 10.3.3.17 | Filtering | `semOMS` (filtering), `Inclusive.diff_of_incl` | full | |
| 10.3.3.18 | Extension with conservativity conditions | `consOK`, `ext_strengths_vacuous` | full | Observation 8. |
| 10.3.3.19 | Interface signatures | `semInterface` | full | |
| 10.3.3.20 | OMS definitions | `semOMSDef`, `omsDefConsOK`, `inconsistent_vacuous` | full | Observation 7. |
| 10.3.3.21 | OMS references | `semRefG`, `GEnv.omsAt?` | full | |
| 10.3.3.22 | Symbols | `semSymbol`, `HetParams.symOf` | full | |
| 10.3.3.23 | Symbol map items | `semSymbolMapItems` | full | |
| 10.3.3.24 | General symbol map items | `semSymbolMapItems` | full | |
| 10.3.3.25 | References (language, logic, syntax) | `GEnv.langOf`, `logicOf`, `serOf` | full | |
| 10.3.4.1 | Mapping definitions | `semMapDef` | full | |
| 10.3.4.2 | Interpretation definitions (condition on reducts, conservativity) | `semInterpDef`, `interpConsOK`, `semRefMapOMS` | full | |
| 10.3.4.3 | Refinement definitions | `semRefDef` | full | |
| 10.3.4.4 | Interpretation types | `semInterpType` | full | |
| 10.3.4.5 | Refinements (RefinementOMS, RefinementNetwork, simple refinements, correctness) | `semRefinement`, `RefSem`, `NetMor`, `NetMor.Restricts`, `NetMor.compose` | full | Index mismatch in the printed composition; `interpreted ... by` has no semantics and is treated like `refined` (Observation 17). |
| 10.3.4.6 | Sets of refinements | `refSetMor`, `semRefinement.semRefinements` | full | |
| 10.3.4.7 | Refinement maps | `semRefMapOMS`, `refSetMor` | full | |
| 10.3.4.8 | Entailment definitions | `semEntailDef` | full | |
| 10.3.4.9 | Entailment types (OMS-OMS, network-OMS, network-network) | `semEntailmentType`, `Graph.sameShape` | full | Network-network: Shape(G1) = Shape(G2) as equal node names and edges (shapes are the unlabelled graphs, nodes identified by name); nodes paired by name. |
| 10.3.4.10 | Equivalence definitions | `semEquivDef` | full | |
| 10.3.4.11 | OMS equivalences | `semOMSEquiv`, `UniqueExt`, `equivalence_p_notp` | full | Condition 3 as printed (Observation 5); a missing mediating OMS, which the text gives no meaning, is read as the empty extension. |
| 10.3.4.12 | Network equivalences | `semNetEquiv` | full | A missing mediating network, which the text gives no meaning, is read as the union (Observation 31). |
| 10.3.4.13 | Conservative extension definitions (as printed) | `semConsExtDef`, `ConsExtSigCond`, `consExt_same_sig` | full | Observation 6. |
| 10.3.4.14 | Alignment definitions with defaults | `semAlignDef` | full | |
| 10.3.4.15 | Alignment types | `semAlignDef` | full | |
| 10.3.4.16 | Alignments: confidence and cardinality conditions, W-shaped graph | `semAlignDef`, `cardOK` | full | Observation 11. |
| 10.3.4.17 | Sets of correspondences | `semCorr.semCorrList` | full | Only within the current logic. |
| 10.3.4.18 | Correspondences and relativization | `semCorr`, `relLabel` | full | Observation 10. |
| Annex A | DOL registry | `DescriptionClaims.registered` | parameter | Registry content not translated. |
| Annex K | Abstract syntax EBNF | `Syntax` | full | Used as the source of the abstract syntax. |
| Annex M.2 | Propositional examples (Consistent, Inconsistent, SingleRealization, Ent) | `m2_read_*`, `m2_consistent`, `m2_inconsistent`, `m2_single`, `m2_ent` | full | Checked in the PL institution; informative annex. |
| Annex M.3 | Engine diagnosis: "only repair3 is a valid interpretation" | `myRepair`, `m3_repair3_valid`, `m3_repair1_invalid`, `m3_repair2_invalid`, `m3_repair3_cons`, `m3_read_diag` | full | Checked in the PL institution; informative annex. |
| Annex C, D, E and other annexes | Conformance of OWL 2, Common Logic, RDF; further logics and translations | - | informative | Annexes C-J are marked (informative) in the document; their few "must" quote other specifications or describe the encoded languages. |

## Validation

- Every part compiles with `lake env lean` (command in FORMALISE.md), in dependency order, to `.olean` files; the top file `LeanSemanticWeb/Specs/Dol.lean` imports all parts and compiles.
- Axioms: `#print axioms` for all 76 theorems in a scratch file outside the repository: 18 use no axioms, 19 only `propext`, 3 `propext` and `Quot.sound`, 36 `propext`, `Classical.choice`, `Quot.sound`.
- Propositional logic (Definition 3): the institution laws, the satisfaction condition, and the inclusive structure with symbols are proved (`PL`, `PLincl`), and the parameters of 10.3 are instantiated with their required properties proved (`plParams`).
- Annex M.2: the basic OMS read as printed (`m2_read_consistent`, `m2_read_inconsistent`, `m2_read_single`); `%consistent`, `%inconsistent`, `%def` and the entailment `Ent` hold as the annotations claim.
- Annex M.3: the comment "only repair3 is a valid interpretation" is confirmed: repair3 holds in every model of MyRepair, and one model (overheating, clogged radiator) refutes repair1 and repair2 and witnesses the `%cons` condition of repair3.
- Minimization (10.3.3.5, propositional analogue of M.6): `{p}` is minimal among the models of `p \/ q`, `{p, q}` is not.
- Concrete syntax: precedence of `and` over `then`, left grouping of repeated operators, parse error for unbraced mixing, printer braces and two round trips, and an M.3-style library fragment with prefix map, logic qualification and `then %mcons` with an unbraced basic OMS.
- 9.7.3: the printed algorithm ignores library prefix maps (`iriOfIdLiteral_ignores_library`); the repaired version resolves `ex:A` and the empty-prefix case (`iriOfId_example`, `iriOfId_noPrefix`).
- Findings proved: Observations 1, 2, 3, 4, 5, 6, 7, 8 each have a theorem named in the table.

## Stated claims not proved

- 10.2: "Subinstitution comorphism preserve the semantics of more advanced DOL structuring constructs such as OMS translation and OMS reduction" is not stated or proved.
- 10.3: "when both the model-level and the theory-level semantics of an OMS are defined, they are compatible" is stated as `OMSSem.Compatible` but not proved for the semantic functions.
- 10.3.2-10.3.4: no general theorem that the graphs produced are well-formed (edges between existing nodes) is proved.
- Annex M.4-M.9 (OWL, Common Logic, alignments) are not checked; their logics are not instantiated.

## Observations

1. 9.7.3, algorithm for mapping identifiers in basic OMS to IRIs: "while P is defined do ... break out of the while loop ... end while / return an error / end if / i ← concat(nsi , ref )". The `return an error` follows the loop unconditionally, so a binding found in an enclosing prefix map is never used and only the prefix map of the basic OMS itself counts. Choice: `iriOfIdLiteral` follows the text, `iriOfIdLiteral_ignores_library` proves the effect, `iriOfId` is the intended version (error only when the loop finds nothing). Rating: possible defect in normative text.
2. 10.3, union of global environments: "defined only if the domains of Γ1 and Γ2 , and of Γ1 .prefix and Γ2 .prefix are disjoint". A library that imports a library declaring one of the same prefixes has no semantics; annex M.4 (`library Mereology`, prefixes `log:`, `ser:`) imports `PropositionalMereology`, which declares the same prefixes ("%% repeat prefix declarations from above"). Choice: followed the text; `union_shared_prefix` proves undefinedness. Rating: possible defect in normative text.
3. 10.3.3.7 / 10.3.3.17, filtering: semBasic requires "Σ ⊆ Σ0", and for `remove` the result is "Σ00 = Σ \ Σ0". With a basic OMS as argument Σ0 contains Σ, so `reject { ... }` always yields the empty signature, and `select { ... }` keeps the whole signature. Choice: followed the text; `Inclusive.diff_of_incl` proves Σ \ Σ0 = ∅. Rating: possible defect in normative text.
4. 10.3.3.12, reductions: "σ = ι : Σ0 → Φ(Σ), where Σ0 = sem(..., Φ(Σ), O.reduction.symbolList)". Σ0 is the smallest signature containing the listed symbols, so `hide s` keeps exactly the hidden symbols instead of removing them. Choice: followed the text; `hide_keeps_listed`, and `hide_p_example` shows `hide p` from `{p, q}` gives `{p}`. Rating: possible defect in normative text.
5. 10.3.4.11, OMS equivalences: condition 3 "for each realization Mi ∈ Real(Oi) there exists a unique realization M ∈ M such that M |Sig(Oi) = Mi" does not require M|Sig(Oi) ∈ Real(Oi) for all M ∈ M. With the empty mediating OMS, `{p} <-> {not p}` satisfies it although the two OMS have no common realization. Also "N1 → N3 ← N3" should read "← N2", and a missing `= OMS` is not given a meaning. Choice: followed the condition (`UniqueExt`), `equivalence_p_notp`; missing mediating OMS read as the empty extension. Rating: possible defect in normative text.
6. 10.3.4.13, conservative extension definitions: "O1 = d.moduleType.module, O2 = d.moduleType.whole ... G is the graph N1 →ι N2 ... ι is an inclusion, when Σ ⊆ Sig(O2) ⊆ Sig(O1)". The inclusion N1 → N2 needs Sig(O1) ⊆ Sig(O2); with Sig(O2) ⊆ Sig(O1) both signatures must be equal, and the conservativity conditions read as if module and whole were swapped. Choice: followed the text (`ConsExtSigCond`); `consExt_same_sig` proves the signatures coincide. Rating: possible defect in normative text.
7. 10.3.3.20, OMS definitions: the conditions name model-conservative, consequence-conservative, monomorphic, definitional, weakly definitional, but not the "not" strengths, so `%inconsistent`, `%unsatisfiable`, `%notccons`, `%notmcons` impose nothing; also the definition is undefined if O.oms fails in any supported logic, and the final current logic is the last supported one. Choice: followed the text; `inconsistent_vacuous`. Rating: possible defect in normative text.
8. 10.3.3.18, extension: conditions are given for model-conservative, implied, consequence-conservative, definitional; `%notmcons`, `%notccons`, `%mono`, `%wdef` impose none. "If e.extensionName is present, the inclusion link is labeled with this name" but no rule creates that link. Choice: followed the text; `ext_strengths_vacuous`; no link is created. Rating: possible defect in normative text.
9. 10.3.3.7, ExtensionOMS / networks: networks "include all inclusions" between their nodes, but an extension creates no import edge of its own, so a network built from an extension misses the edge. Choice: followed the rules. Rating: narrow.
10. 10.3.4.18, single correspondences: "sem(Γ, Σ1 , c.generalizedTerm) = sym1, sem(Γ, Σ2 , c.symbolRef ) = sym2", while the syntax `Symbol [Relation] [Confidence] GeneralizedTerm` puts the source symbol first. Choice: followed the semantics text (`semCorr`). Rating: possible defect in normative text.
11. 10.3.4.16, alignments: the semantics "is not defined ... if cvalues = True and then at least one of the correspondences in C has a confidence value different than 1", so any alignment with a confidence below 1 has no semantics. Choice: followed the text. Rating: narrow.
12. 10.3.3.7, ApproximationOMS: the edge label "ι : Φ(Σ) → Sig(O.oms)" mixes signatures of two institutions and points the wrong way for a projection; "∩ Sen(Sig(O.oms))" is read as Sen(Φ(Σ)). Choice: edge labelled with the morphism and Φ(ι). Rating: narrow.
13. 10.3.3.7, TranslationOMS: the language translation is checked against Γ.logic though it applies to Inst(O.oms), and the result is written "(Σ00 , ...)" with an undefined Σ00. Choice: Inst(O.oms), result signature Σ0. Rating: narrow.
14. 10.3.3.3, OMS references: a new node with an edge labelled "the inclusion of Σ in Σ0" from the node of locId; that node need not exist in Γ.imports and the label's types do not match. Choice: identity link from the stored node. Rating: narrow.
15. 10.3.3.7, QualifiedOMS: the prose says the change of context is local, the formula returns the inner Γ''. Choice: restore the current triple. Rating: narrow.
16. 10.3.2, insert: network elements are looked up by their IRI, but OMS definitions store their semantics under postfixLogicIRI(name, logic) (10.3.3.20). Choice: look up the bare IRI, then the postfixed one for the current logic. Rating: possible defect in normative text.
17. 10.3.4.5, refinements: the composition index "(σ2)σ1G(n)" does not match the node sets, and the grammar's "interpreted ... by" form has no semantic rule; GroupOMS and NetworkName cannot be told apart syntactically. Choice: compose by node names; `interpreted` treated as `refined`. Rating: narrow.
18. 9.8.1.1, keywords: `interpreted`, `by`, `%satisfiable`, `%unsatisfiable` occur in the grammar but are not in the keyword table; the alignment semantics values `SingleDomain`, `GlobalDomain`, `ContextualizedDomain` are capitalised against "Keywords are always written lowercase"; annex M.7 uses ids `1:Bank`, which are not `Id`s and clash with CURIE syntax. Choice: table as printed (`unreserved_grammar_keywords`, `alignment_keywords_not_reserved`, `annexM7_ids_not_Id`). Rating: narrow.
19. 10.3, sameName: "The relation represented by sameNameI (Σ1 , Σ2 ) must be an equivalence relation", but it relates symbols of two different signatures. Choice: not imposed. Rating: narrow.
20. 2.3: "There are seven levels of conformance of a serialization", but five are listed (two CURIE levels are said to be independent). Choice: five levels plus the CURIE hierarchy. Rating: narrow.
21. 9.5.2: `BasicOMS ::= <language and serialization specific>` gives no way to find the end of an unbraced basic OMS, and OWL Manchester syntax uses `and` (annex M.4 "Person and Female"), a DOL keyword. Choice: unbraced basic OMS runs to `end` or `then`. Rating: narrow.
22. 9.5.2: `ClosableOMS ::= '{' BasicOMS '}'` and `GroupOMS ::= '{' OMS '}'` both match `{ A }`. Choice: group OMS first, braced basic OMS otherwise. Rating: narrow.
23. 9.5.2: `Approximation ::= 'keep' InterfaceSignature [...] | 'keep' LogicRef`: both are IRIs. Choice: interface signature. Rating: narrow.
24. 10.3: "Each language is required to have a default logic and serialization", but 10.3.3.10/12 also use "the default language and serialization for logic logic0", which is not required. Choice: added to `HetLogicEnv` (`logicDefaultLang`, `logicDefaultSer`). Rating: narrow.
25. 2.2.1, Figure 2.1: "following both possible paths from L1 to I2 leads to the same result" with the bottom arrow an "institution (co)morphism" from I1 to I2. An institution morphism maps signatures from I1 to I2 but sentences from I2 back to I1, so for a morphism there is no path from L1's sentences to I2's sentences through I1. Choice: for a morphism the translated signature is Φ of the source signature and a target sentence belongs to the translated theory exactly when its α-image belongs to the source theory (`LangTransCommutesMor`, `LangTransConforms`). Rating: narrow.
26. 2.3, prefixed CURIE conformance: "A serialization that conforms with respect to prefixed CURIE is not required to support CURIEs with no prefix: its declaration of DOL-conformance may forbid the use of prefixed CURIEs." Forbidding prefixed CURIEs contradicts the level's name and the preceding clause; "no-prefix CURIEs" is evidently meant (forbidding prefixed CURIEs is the "Non-prefixed names only" level, which 9.7.3 treats separately). Choice: the declaration may forbid no-prefix CURIEs (`PrefixedCurieDecl.noPrefixAllowed`). Rating: possible defect in normative text.
27. 9.4.2 / 9.8: `Id ::= Letter LetterOrDigit*`, but `Letter` and `LetterOrDigit` are defined nowhere in the document (they occur only in this production). Choice: the letter and digit classes of NR17, the character standard named in 9.8 (`UcsClasses`). Rating: narrow.
28. 9.7.4: `MaybeEmptyCURIE ::= [Prefix] RefWithoutComma` with `Prefix ::= NCName ':'`, and `Path` includes `ipath-rootless` of NR11, whose segments admit `:`. So `ex:A` is both the prefixed CURIE (`ex`, `A`) and the no-prefix CURIE with reference `ex:A`; the grammar does not say which abstract syntax it denotes. Choice: the membership predicate accepts both readings (`curieReadings`, `curie_two_readings`); the parser takes the prefixed reading at the first `:` (`wordIRI`), as 9.7.3 does. Rating: possible defect in normative text.
29. 10.3.3.2, basic OMS in a local environment: "M' = {M ∈ M | M |= ∆'}" where M is a class of Σ-realizations and ∆' are Σ'-sentences with Σ ⊆ Σ'. Choice: M' = {M ∈ Real(Σ') | M|Σ ∈ M, M |= ∆'} (`semBasicL`). Rating: possible defect in normative text.
30. 10.3.3.12, reductions: "ρ = sem(O.reduction.omsLanguageTranslation) : Γ.logic → logic0" with result type "(Morphism, SignatureMorphism)", while 10.3.3.10 gives the same nonterminal `OMSLanguageTranslation` a comorphism as semantics. Choice: in a reduction, named translations are looked up as institution morphisms and default ones as default projections (`semLogicRed`). Rating: narrow.
31. 10.3.4.12, network equivalences: the grammar makes the mediating network optional (`Network '<->' Network ['=' Network]`), but the semantics uses "n3 = t.mediatingNetwork" without saying what a missing one means (the same gap as for OMS equivalences, Observation 5). Choice: the union of the two networks (`semNetEquiv`). Rating: narrow.
32. 9.6.2, refinement maps: "RefMap ::= 'via' ( OMSRefinementMap | NetworkRefinementMap )" with "OMSRefinementMap ::= LanguageTranslation [SymbolMap] | [LanguageTranslation] SymbolMap" and "NetworkRefinementMap ::= Refinement ( ',' Refinement )*": since a `GeneralSymbolMapItem` may be a bare `Symbol` and a `Refinement` may be a bare `GroupOMS` reference, `A refined via p, q to B` is both an OMS refinement with symbol map `p, q` and a network refinement through `p` and `q`; also `Refinement 'refined' [RefMap] 'to' Refinement` leaves the grouping of `A refined to B refined to C` open. Choice: a map containing `translation` or `|->` is an OMS refinement map, otherwise a network refinement map; refinements group to the left (`pRefRest`, `pRefinement`, `refmap_two_readings`, `refEx_roundtrip`). Rating: possible defect in normative text.
