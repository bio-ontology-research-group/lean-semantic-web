# Lexicon Model for Ontologies (OntoLex-lemon): Lean translation coverage

## Documents

- Lexicon Model for Ontologies: Community Report, 10 May 2016. W3C Ontology-Lexicon Community Group, **Final Community Group Report** (not a W3C Recommendation, not on the Standards Track). https://www.w3.org/2016/05/ontolex/ . Saved as `full/ontolex/src/ontolex.html` (text extraction `ontolex.txt`) under the scratch directory; Figures 6 and 7 (the two lime formulas, images only) saved as `formula_avg.png` and `percentage.png` and read from the images. No errata page exists.
- Consulted only to confirm observations (not translated): the OWL file served at http://www.w3.org/ns/lemon/ontolex.ttl (RDF/XML; the same file is served for the synsem, decomp, vartrans and lime URLs), saved as `ontolex.owl`.
- No earlier fragment module or audit report exists for this area.

Lean files: `Owl2Verify/SemWeb/Full/Ontolex.lean` (umbrella, plus the consistency theorem) and `Ontolex/{Vocab,Axioms,Semantics,Modules,ExamplesCore,ExamplesSynsem,ExamplesVartransLime,Gaps}.lean`, namespace `Owl2Verify.SemWeb.Full.Ontolex`.

## Summary

165 items in the inventory: 131 full, 6 simplified, 5 parameter, 1 omitted, 22 informative. Lean: 3,374 lines in 9 files; 126 theorems, no anonymous examples (about 60 theorems check the document's worked examples).

The document has no model-theoretic section; its definition blocks state OWL axioms "paraphrased in natural language" (Section 2.3). All 83 definition blocks are transcribed axiom by axiom (176 axioms) and given the OWL 2 meaning of each construct.

Limits in plain words:
1. The meaning of the axioms is the OWL 2 one, built inside the module (a small interpretation structure), not imported from the OWL 2 Direct Semantics module; the checker that decides examples is a sound but incomplete forward-chaining closure over the rule-expressible axioms (sub-class/property, domain/range with named classes, inverse, symmetric, two-step chains), plus a closed-world (unique-names) reading of every axiom used as an integrity check. Agreement of the closed-world check with the model theory is proved for the functional characteristic and for the rule axioms on closed graphs, not for cardinality restrictions.
2. Several readings are not given by the text and were chosen: how an ontology mapping, its submaps and optional arguments combine into a logical formula (4.2-4.3), how phrase-structure trees yield word order (5.3), and the default inheritance of entry properties to forms (8.1).
3. Examples are transcribed by hand from Turtle with numeric node codes (no Turtle parser); external vocabularies (LexInfo, SKOS, VoID, VOAF, OLiA, Dublin Core) are opaque names except where a declaration is needed (LexInfo argument properties as sub-properties of synArg, as 4.1 requires).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1, 2, 2.1 | Overview, purpose, non-goals | none | informative | Informative prose, no formal content. |
| 2.2 | Five module namespaces | `Module`, `Module.ns` | full | Verbatim. |
| 2.2 | "All modules may be imported from ... http://www.w3.org/ns/lemon/all" | `allModulesUrl` | full | |
| 2.3 | Prefix declarations for all examples (17 prefixes) | `conventionPrefixes`, `conventionPrefixes_agree_2_2` | full | Verbatim, including the skos prefix as printed (Observation 5). |
| 2.3 | "Axioms will be paraphrased in natural language" | none | informative | Statement of the authors' presentation convention; the axioms themselves are translated block by block (`CE`, `Ax`, `Ax.sat`). |
| 2.3 | "instances of the model adhere to the RDF 1.1 specification" | `Node`, `Triple`, `Graph` | parameter | RDF 1.1 itself is not re-translated; literals carry their lexical form, value spaces are a field `Interp.dt` with typing hypothesis `Interp.litsTyped`. |
| 2.3 | Language tags adhere to BCP 47, ISO 639 code, optional ISO 3166-1 code, further subtags | `LangTagSpec`, `LangTagSpec.conforms`, `tagShapeOk`, `example_tags_shape` | parameter | BCP 47 grammar and code lists are parameters; the shape described in the text is checked. |
| 2.3 | Prefix omission in definitions; use of LexInfo in examples | none | informative | Editorial conventions. |
| 3.1 | Lexical Entry (Class): SubClassOf lexicalForm min 1 Form, canonicalForm max 1 Form, semiotics:Expression | `axLexicalEntry` | full | |
| 3.1 | Word (Class) | `axWord` | full | |
| 3.1 | Multiword Expression (Class) | `axMultiwordExpression` | full | |
| 3.1 | Affix (Class) | `axAffix` | full | |
| 3.1 | "A Lexical Entry thus needs to be associated with at least one form, and has at most one canonical form" | `cwCheck`, `violations`, `ex31_violations`, `twoCanonical_violations` | full | Integrity (closed-world) reading of the same axioms. |
| 3.2 | Form (Class): writtenRep min 1 rdf:langString | `axForm` | full | |
| 3.2 | Lexical Form (Object Property) | `axLexicalForm` | full | |
| 3.2 | Written Representation (Datatype Property) | `axWrittenRep` | full | |
| 3.2 | Phonetic Representation (Datatype Property) | `axPhoneticRep` | full | |
| 3.2 | Representation (Datatype Property) | `axRepresentation` | full | |
| 3.2 | Canonical Form (Object Property), functional, sub-property of lexicalForm | `axCanonicalForm` | full | |
| 3.2 | Other Form (Object Property) | `axOtherForm` | full | |
| 3.2 | Morphological Pattern (Object Property) | `axMorphologicalPattern` | full | Domain only, as in the text. |
| 3.2 | "recommended to use the rdfs:label property to indicate the canonical form" | `labelRecommendation`, `exCanonical_label_recommendation` | full | |
| 3.2 | Lemma conventions (infinitive, singular, positive form; head word for multiword entries); forms not for orthographic variants; multiword full and abbreviated forms distinct | none | omitted | Lexicographic guidance with no formal content (depends on the language). |
| 3.3 | Denotes (Object Property): domain, range, sub-property of semiotics:denotes, InverseOf isDenotedBy, PropertyChain sense o reference | `axDenotes` | full | PropertyChain read as OWL 2 chain inclusion. |
| 3.3 | "Properties ... for linking to ontologies have an inverse property named as "is x-ed by"" | `inversePairs`, `inversePairs_in_ontology` | full | |
| 3.3, 3.4, 3.6 | The six inverse properties (isDenotedBy, isSenseOf, isReferenceOf, isEvokedBy, isLexicalizedSenseOf, isConceptOf) | `Term`, `Ax.inverse` axioms | full | No blocks of their own; axioms from the partners' InverseOf lines. |
| 3.3 | The target of denotes may be a class, property, datatype property; agnostic to the ontology language | `axDenotes` (range `top`) | informative | A permission ("may"); the range axiom is `axDenotes`. |
| 3.4 | LexicalSense (Class): reference exactly 1, isSenseOf exactly 1 LexicalEntry, semiotics:Meaning | `axLexicalSense` | full | |
| 3.4 | "The chain sense ∘ reference is equivalent to the property denotes" | `denotesEquivalence`, `exTroll_chain_vs_equivalence` | full | Differs from the block's chain inclusion (Observation 6). |
| 3.4 | Sense (Object Property), InverseOf isSenseOf, inverse functional | `axSense` | full | |
| 3.4 | Reference (Object Property), domain LexicalSense or synsem:OntoMap, functional | `axReference` | full | |
| 3.5 | Usage (Object Property) | `axUsage` | full | |
| 3.5 | "How exactly constraints on the usage of senses are defined is not specified by lemon" | none | informative | States that lemon specifies nothing here. |
| 3.6 | Lexical Concept (Class) ⊑ skos:Concept | `axLexicalConcept` | full | |
| 3.6 | Evokes (Object Property), InverseOf isEvokedBy, Property Chain sense o isLexicalizedSenseOf | `axEvokes` | full | |
| 3.6 | "similar to how a lexical entry denotes an ontology reference" | `evokesEquivalence` | informative | An analogy, not a requirement; `evokesEquivalence` is kept as the reading by analogy with 3.4. |
| 3.6 | Lexicalized Sense (Object Property) | `axLexicalizedSense` | full | |
| 3.6 | Concept (Object Property), domain owl:Thing | `axConcept` | full | |
| 3.6 | Concept Set (Class): ⊑ skos:ConceptScheme, void:Dataset; EquivalentClass skos:inScheme min 1 LexicalConcept | `axConceptSet`, `conceptSet_as_written`, `exConceptSet_violations` | full | As written (Observation 1). |
| 3.6 | Gloss via skos:definition; concept linked to set via skos:inScheme | none | informative | A permission ("can be added") and a description of how concepts are linked to a concept set; the Concept Set axioms are `axConceptSet`. |
| 4.1 | Syntactic Frame (Class) | `axSyntacticFrame` | full | Empty block. |
| 4.1 | Syntactic Behavior (Object Property), inverse functional | `axSynBehavior` | full | |
| 4.1 | "Each lexical entry should have its own syntactic frame instance, generic behavior such as 'transitive' should be captured by classes" | `axSynBehavior` (InverseFunctional) | full | |
| 4.1 | Syntactic Argument (Class) | `axSyntacticArgument` | full | Empty block. |
| 4.1 | SynArg (Object Property) | `axSynArg` | full | |
| 4.1 | "the external property used needs to be a sub-property of synArg" | `frameArgPropsOk`, `exOwn_argProps`, `lexinfoDecls` | full | External declarations are a parameter list. |
| 4.2 | OntoMap (Class) | `axOntoMap` | full | Empty block. |
| 4.2 | ontoMapping (Object Property), functional and inverse functional | `axOntoMapping` | full | "exact 1:1" (Observation 9). |
| 4.2 | "recommended that ... these two entities are defined using the same URI" | `sameUriRecommendation`, `exFather_same_uri` | full | |
| 4.2 | ontoCorrespondence (Object Property) | `axOntoCorrespondence` | full | |
| 4.2 | Predicate table (Class / Property / Individual; arity 1 / 2 / 0; notations) | `PredType`, `PredType.arity`, `predicateTable` | full | Three rows verbatim. |
| 4.2 | Is A (Object Property) | `axIsA` | full | |
| 4.2 | Subject of Property (Object Property) | `axSubjOfProp` | full | |
| 4.2 | Object of Property (Object Property) | `axObjOfProp` | full | |
| 4.2 | Argument positions of isA / subjOfProp / objOfProp | `correspondencePosition`, `correspondencePosition_within_arity` | full | |
| 4.2 | Marker (Object Property) | `axMarker` | full | |
| 4.2 | "Predicates with an arity of more than two can be represented by complex senses" | `reading` (submaps) | informative | A permission ("can be represented"); the reading of complex senses is the row 4.3. |
| 4.3 | Submap (Object Property) | `axSubmap` | full | |
| 4.3 | Submaps "together bind the arguments": meaning of a complex mapping | `Atom`, `Reading`, `mapAtoms`, `reading`, `exLaunch_reading`, `exGive_ditransitive`, `exGive_same_meaning` | simplified | Conjunction of atoms; arguments of other frames dropped; free arguments existential; submaps one level deep (all examples). |
| 4.3 | Optional (Datatype Property) | `axOptional` | full | |
| 4.3 | Optional argument "existentially quantifier over" when not realised | `reading` (omitted list), `omissionAllowed`, `exLaunch_optional` | full | |
| 4.3 | "It is generally only advised to use this property with complex senses" | none | informative | Advice. |
| 4.4 | condition (Object Property) ⊑ usage | `axCondition` | full | |
| 4.4 | propertyDomain (Object Property) | `axPropertyDomain` | full | |
| 4.4 | propertyRange (Object Property) | `axPropertyRange` | full | Description text (Observation 4). |
| 4.4 | "propertyDomain or propertyRange ... do not modify ... the ontological status" | `conditions_do_not_commit` | full | |
| 5.1 | Subterm (Object Property) | `axSubterm` | full | |
| 5.1 | subterm "does neither indicate the specific inflected word ... nor the position" | none | informative | States what the property does not indicate; no requirement. |
| 5.2 | Component (Class) | `axComponent` | full | Empty block. |
| 5.2 | Constituent (Object Property) | `axConstituent` | full | |
| 5.2 | Corresponds To (Object Property) | `axCorrespondsTo` | full | |
| 5.2 | Order by rdf:_1, rdf:_2; "constituent alone is not sufficient to specify the order" | `orderedConstituents`, `exComponents_unordered`, `exComunidad_order` | full | |
| 5.2 | Inflectional information on components | none | informative | "It may be necessary" to attach inflectional properties of an external vocabulary; no requirement. |
| 5.3 | Phrase structure: components as tree nodes | `phraseYield`, `exPhrase_yield`, `exKnow_no_order` | simplified | Yield of leaves in rdf:_n order, fuel-bounded depth. |
| 5.3 | Frame as target of correspondsTo, components for arguments | `exKnow_range_conflict` | full | Conflicts with the range (Observation 10). |
| 5.3 | Phrase tags via olia:hasTag | none | informative | Describes the use of an external property in the example; no requirement. |
| 6.1 | lexicalRel (Object Property) | `axLexicalRel` | full | |
| 6.1 | senseRel (Object Property) | `axSenseRel` | full | |
| 6.1 | "these properties should not be used directly but instead a sub-property should be introduced" | none | informative | Advice; depends on external vocabularies. |
| 6.1 | Lexico-Semantic Relation (Class): relates exactly 2 (LexicalEntry OR LexicalSense OR LexicalConcept) | `axLexicoSemanticRelation`, `entrySenseConcept` | full | |
| 6.1 | Reification of a relationship by an individual | `reifiedPairs`, `directPairs`, `samePairs` | full | |
| 6.1 | relates (Object Property) | `axRelates` | full | |
| 6.1 | source (Object Property) | `axSource` | full | |
| 6.1 | target (Object Property) | `axTarget` | full | |
| 6.1 | Lexical Relation (Class) | `axLexicalRelation`, `exFao_no_violations`, `threeRelated_violation` | full | |
| 6.1 | Examples of lexical relations (derivational, morphosyntactic, abbreviation) | none | informative | Informative categories. |
| 6.1 | Category (Object Property), functional | `axCategory` | full | No range is given. |
| 6.1 | Sense Relation (Class) | `axSenseRelation` | full | |
| 6.1 | Terminological Relation (Class) | `axTerminologicalRelation` | full | |
| 6.1 | Categories of terminological relations (diatopic, diaphasic, ...) | none | informative | Informative. |
| 6.1 | conceptRel (Object Property) | `axConceptRel` | full | |
| 6.1 | Conceptual Relation (Class) | `axConceptualRelation` | full | |
| 6.2 | Three levels of translation equivalence | `sharedReference`, `axTranslationClass`, `axTranslatableAs` | full | |
| 6.2.1 | Translation as shared reference | `sharedReference`, `exShared_pairwise` | full | |
| 6.2.2 | Translation (Class) ⊑ SenseRelation | `axTranslationClass` | full | |
| 6.2.2 | "two lexical entries in different languages" | `differentLanguages`, `entryLanguages`, `zip_different_languages` | full | Languages from dct:language and lime:language values. |
| 6.2.2 | translation (Object Property) ⊑ senseRel | `axTranslationProp` | full | |
| 6.2.2 | translation property "regarded as equivalent to the reification" | `translationEquivalence`, `translationEquivalenceCW`, `zip_same_translation`, `zip_equivalence_cw` | full | |
| 6.2.3 | translatableAs (Object Property): domain, range, symmetric, "Subproperty of: isSenseOf o translation o sense" | `axTranslatableAs`, `translatableAs_as_written`, `translatableAs_chains` | full | Last line as written (Observation 2). |
| 6.2.3 | Intended entry-to-entry composition | `translatableAsTypedChain` | simplified | sense o translation o isSenseOf, a reading not in the text. |
| 6.2.4 | Translation Set (Class) | `axTranslationSet` | full | Empty block. |
| 6.2.4 | trans (Object Property) | `axTrans`, `exTransSet_types` | full | |
| 7 | Three metadata entities and three kinds of sets | `LimeRel`, `LimeRel.dataset` | full | |
| 7.1 | Lexicon (Class): entry min 1, language exactly 1 rdfs:Literal, void:Dataset | `axLexicon` | full | Observation 7. |
| 7.1 | Entry (Object Property) | `axEntry` | full | |
| 7.1 | Language (Datatype Property) | `axLanguage` | full | |
| 7.1 | "all entries in the same lexicon should be in the same language and ... consistent with the language tags used on all forms" | `lexiconLanguageConsistent`, `exLexicon_language_consistent` | simplified | Primary subtag of form tags compared with the lexicon's lime:language. |
| 7.1 | Recommendation: dct:language with Lexvo (iso639-3) or Library of Congress (iso639-1) IRIs | `Gaps.lexvoIri`, `Gaps.locIri`, `Gaps.DctLanguageRecommended`, `Gaps.exLexSet_language_iris` | parameter | The two IRI patterns are translated; the code lists of ISO 639-1 and ISO 639-3 are arguments. The printed example uses lexvo.org without www (Observation 20). |
| 7.1 | Lexical Entries (Datatype Property): "number of distinct lexical entries" | `axLexicalEntries`, `countB`, `exLexicon_lexicalEntries` | full | |
| 7.1 | Linguistic Catalog (Object Property): domain, "SubPropertyOf: voaf:Vocabulary" | `axLinguisticCatalog` | full | As written (Observation 3). |
| 7.2 | Lexicalization Set (Class): void:Dataset, lexiconDataset max 1, referenceDataset exactly 1, partition only, lexicalizationModel exactly 1 | `axLexicalizationSet`, `exLexSet_violations` | full | Unqualified last restriction (Observation 8). |
| 7.2 | Reference Dataset (Object Property) | `axReferenceDataset` | full | |
| 7.2 | Lexicon Dataset (Object Property) | `axLexiconDataset` | full | |
| 7.2 | Lexicalization Model (Object Property) ⊑ void:vocabulary | `axLexicalizationModel` | full | |
| 7.2 | Possible values of lexicalizationModel (RDFS, SKOS, SKOS-XL, lemon) | none | informative | "Possible values include (but are not limited to)": an open list of examples, no requirement. |
| 7.2 | References (Datatype Property): distinct vocabulary elements lexicalized | `axReferences`, `countA` | full | |
| 7.2 | references "can be obviously smaller than the number of entities" | `countA_le_card` | full | Proved. |
| 7.2 | Lexicalizations in lemon: denotes or sense o reference | `rlexOf`, `exCat_relations` | full | |
| 7.2 | Lexicalizations in RDFS (rdfs:label) and SKOS(-XL) labels | `Gaps.rdfsLexicalizations`, `Gaps.skosLexicalizations`, `Gaps.labelLexicalizations` | parameter | The label properties define the pairs of a lexicalization; the SKOS and SKOS-XL property nodes are arguments. |
| 7.2 | Recommendation to ignore the owl:Ontology resource when counting entities | `countableEntities` | full | |
| 7.2 | Lexicalizations (Datatype Property) | `axLexicalizations`, `cardinality` | full | |
| 7.2 | "should in most cases be the same as the total number of lexical senses" | `Gaps.sensesOfLexicon`, `Gaps.LexicalizationsAsSenses`, `Gaps.lexicalizations_examples` | full | Stated as a predicate on a lexicalization set and its lexicon (the recommendation, "in most cases", is not a hard condition). |
| 7.2 | Average Number of Lexicalizations (Datatype Property) | `axAvgNumOfLexicalizations` | full | |
| 7.2 | Figure 6: avgNumOfLexicalizations = \|LexicalizationSet\| / \|Ontology\| | `avgNumOfLexicalizationsFormula`, `figure6_eq_averageA` | full | Read from the image. |
| 7.2 | Percentage (Datatype Property) | `axPercentage` | full | |
| 7.2 | Figure 7: percentage = \|{o ∈ Ontology \| ∃ l : LexicalEntry(l) ∧ (o,l) ∈ LexicalizationSet}\| / \|Ontology\| | `percentageFormula` | full | A ratio, not times 100 (Observation 13). |
| 7.2 | Decimal values of ratios in examples | `Ratio`, `Ratio.truncatesTo`, `Ratio.roundsTo` | full | Both readings defined (Observation 11). |
| 7.3 | Partition (Object Property) ⊑ void:subset | `axPartition` | full | |
| 7.3 | Partition as "logical subset" | `partition_references_le` | simplified | Subset of pairs; proved monotonicity of references. |
| 7.3 | Resource Type (Object Property), functional | `axResourceType` | full | |
| 7.4 | Lexical Linkset (Class) | `axLexicalLinkset` | full | |
| 7.4 | Conceptual Dataset (Object Property) | `axConceptualDataset` | full | |
| 7.4 | Concepts (Datatype Property) | `axConcepts` | full | |
| 7.4 | Links (Datatype Property) | `axLinks` | full | |
| 7.4 | Average Number of Links (Datatype Property) | `axAvgNumOfLinks` | full | |
| 7.4 | "references, percentage and partition properties apply to the lexical linkset in the same way" | `linkStats`, `limeTable` | full | |
| 7.5 | Conceptualization Set (Class) | `axConceptualizationSet` | full | |
| 7.5 | Conceptualizations: pairs of entry and evoked concept | `rconOf` | full | |
| 7.5 | Conceptualizations (Datatype Property) | `axConceptualizations` | full | |
| 7.5 | Average Ambiguity (Datatype Property) | `axAvgAmbiguity` | full | |
| 7.5 | Average Synonymy (Datatype Property) | `axAvgSynonymy` | full | |
| 7.5 | WordNet mapping (synsets, words, senses) | `wordnetMapping75` | full | Data. |
| 7.6 | Sets L, O, C; Rlex ⊆ O×L, Rcon ⊆ L×C, Rlinks ⊆ O×C | `LimeRel`, `relWithin`, `rlexOf`, `rconOf`, `rlinkOf` | full | |
| 7.6 | cardinality(Ri) | `cardinality` | full | Distinct pairs. |
| 7.6 | count(πA(Ri)) | `countA` | full | |
| 7.6 | count(πB(Ri)) | `countB` | full | |
| 7.6 | coverageA(Ri) | `coverageA` | full | |
| 7.6 | averageA(Ri) | `averageA` | full | |
| 7.6 | averageB(Ri) | `averageB` | full | |
| 7.6 | Table: lime property per relation and measure (18 cells) | `limeTable`, `limeTable_domains` | full | Each property's domain contains its row's dataset. |
| 7.6 | Statistics of the three relations | `lexStats`, `conStats`, `linkStats` | full | |
| 7.7 | Three entity types; four publication scenarios | `PubEntity`, `Scenario`, `Scenario.sources`, `scenarios_partition` | full | |
| 7.7 | Concept sets as independent datasets, VoID linksets between concept sets | none | informative | Informative. |
| 8 | "The lemon model does not prescribe any vocabulary" for linguistic description | none | informative | Informative. |
| 8.1 | LexInfo definitions of partOfSpeech and noun; list of morphosyntactic properties | `Gaps.lexinfoDefinitions`, `Gaps.morphosyntacticProperties` | full | The printed definitions of lexinfo:partOfSpeech and lexinfo:noun (numeric node codes for the external IRIs) and the list of 16 properties. |
| 8.1 | "By default ... a property of a lexical entry also holds for all its forms" | `inheritToForms`, `exSpiaggia_inherit` | simplified | Copy unless the form has its own value; property list is a parameter. |
| 8.1 | LexInfo axiom Noun ≡ ∃ partOfSpeech.NounPOS; recommendation to use both type and partOfSpeech | `Gaps.axNoun`, `Gaps.TypeAndPartOfSpeech`, `Gaps.geneesmiddel_both` | full | The axiom as an `Ax` and the recommendation to state both type and partOfSpeech as a check on graphs. |
| 8.2 | Paradigmatic description | none | informative | Informative. |
| 8.3 | LexInfo argument types | `lexinfoDecls` (for the examples only) | parameter | External ontology; only the sub-property declarations needed by 4.1 are stated. |
| 8.4 | LexInfo axiom TransitiveFrame ≡ VerbFrame ⊓ (=1 subject ⊓ =1 directObject) | `Gaps.TransitiveFrameAxiom`, `Gaps.transitiveFrameCheck` | full | The equivalence over an interpretation (class intersection is not a `CE` constructor) and its closed-world check. |
| 8.5 | Other properties (translation confidence via PROV) | none | informative | Informative. |
| 9.1 | Lexical net mapping (Synset, Word, Sense, Lemma) | `lexicalNetMapping91` | full | Data. |
| 9.1 | Global WordNet example | `sense_class_undefined` | informative | An example (non-normative); its use of the undefined class ontolex:Sense is Observation 15. |
| 10.1 | Recommended linking of skos:Concept to lexical entries | `Gaps.LinksByEvokes`, `Gaps.exFinancial_recommendation`, `exFinancial_consequences` | full | The recommendation to relate a skos:Concept and an entry by evokes/isEvokedBy as a predicate on graphs; the printed example does not satisfy it (Observation 16). |
| 10.1-10.3 | SKOS-XL caveat, LMF differences, Open Annotation | none | informative | Informative. |

Status counts (rows above): full 131, simplified 6, parameter 5, omitted 1, informative 22 (165 rows).

## Validation

- Every file compiles with zero errors, one at a time with `lake env lean -o/-i`, in the order Vocab, Axioms, Semantics, Modules, ExamplesCore, ExamplesSynsem, ExamplesVartransLime, then the umbrella `Ontolex.lean`.
- `#print axioms` (scratch file outside the repository) on 23 main theorems: only `propext`, `Classical.choice`, `Quot.sound`; several use none.
- grep for sorry, axiom, native_decide, unsafe, partial, opaque, implemented_by, extern: no use (matches are the word "axiom" in doc comments).
- Vocabulary: 89 terms, 83 blocks, distinct URIs, per-module and per-kind counts (`Term.all_length`, `Term.blocks_count`, `Term.uris_nodup`, `Term.module_counts`, `Term.kind_counts`); 176 axioms (`ontology_length`), each about its own term (`axioms_about_own_term`); ontology consistent (`ontology_consistent`).
- Model theory: soundness of the closure (`entails_of_mem_closure`), Herbrand model of a closed graph for the rule axioms (`herb_sat_ruleAx`), non-entailment certificate (`not_ruleEntails`), closed-world/semantic agreement for functional (`cwCheck_functional_iff`).
- No official test suite exists; the document's worked examples are the test cases. Checked (by `decide +kernel`): 3.1 entries (`ex31_*`); 3.2 child, colour, privacy, cat/marry/high, marry/marries (`exChild_*`, `exColor_*`, `exPrivacy_*`, `exCanonical_*`, `exOtherForm_*`, `twoCanonical_violations`); 3.3 troll (`exTroll_*`); 3.4 consumption (`exConsumption_*`, `sharedSense_violations`); 3.5 rivière/fleuve (`exUsage_sense_types`); 3.6 WordNet cat example, all ten derived triples entailed by five (`exCat_redundant`, `exCat_evokes_rounds`) and the concept set (`exConceptSet_*`); 4.1-4.3 own, father, operate, launch, give, female (`exOwn_*`, `exFather_*`, `exOperate_*`, `exLaunch_*`, `exGive_*`, `exFemale_*`); 4.4 ride (`semArg_undefined`); 5.1-5.3 (`exSubterm_entries`, `exComponents_unordered`, `exComunidad_order`, `exPhrase_yield`, `exKnow_*`); 6.1 FAO, surrogate mother, phthisis (`exFao_*`, `threeRelated_violation`, `exSurrogate_no_violations`, `exPhthisis_*`); 6.2.1-6.2.4 (`exShared_pairwise`, `zip_*`, `exCorner_symmetric`, `translatableAs_*`, `exTransSet_types`); 7.1 lexicon (`exLexicon_*`); 7.2 Japanese lexicalization set and the 20/30 example (`exLexSet_*`, `exAvg_*`); 7.3 (`exPartition_consistent`); 7.5 WordNet averages (`exWordnet_averages`); 8.1 spiaggia (`exSpiaggia_inherit`); 9.1 (`sense_class_undefined`); 10.1 (`exFinancial_consequences`).

## Stated claims not proved

- Agreement of the closed-world check with the model theory for cardinality, universal and union restrictions (only functional, and the rule axioms on closed graphs, are proved). Consequently consistency of individual example graphs with the full ontology is not proved; only conformance under the closed-world reading is checked, and consistency of the ontology alone is proved with the empty model.
- Completeness of the closure (not claimed by the document; the closure is sound only).
- No theorem or complexity claim is stated in the document itself.

## Observations

1. 3.6 Concept Set: "EquivalentClass: skos:inScheme min 1 LexicalConcept". skos:inScheme goes from a concept to its scheme, so this says a concept set is something that is itself in a scheme that is a lexical concept, and that anything in a lexical-concept scheme is a concept set; the intended reading is surely "has at least one lexical concept in it" (inverse of inScheme). Choice: transcribed as written (`axConceptSet`); `conceptSet_as_written` proves the literal consequence and `exConceptSet_violations` shows the document's own concept set fails it under the closed-world reading while the inverse reading holds (`exConceptSet_inverse_reading`). The OWL file has the same restriction. Rating: possible defect in normative text. New.
2. 6.2.3 translatableAs: "Subproperty of: isSenseOf o translation o sense". The chain is ill-typed for a property between entries (isSenseOf starts at a sense, translation at a sense, not at an entry); the composition from entry to entry is sense o translation o isSenseOf; and "sub-property of a chain" is not expressible in OWL 2 (only the converse inclusion is). Choice: transcribed literally (`subPropOfChain`); `translatableAs_as_written` proves that read literally every entry that is translatable as something is also a LexicalSense, and `translatableAs_chains` shows the literal chain relates nothing in the 6.2.2 example while the typed one relates the two entries. Rating: possible defect in normative text. New.
3. 7.1 Linguistic Catalog: "SubPropertyOf: voaf:Vocabulary". voaf:Vocabulary is a class (7.2 uses it as one: "a owl:Ontology, voaf:Vocabulary"); a range was presumably meant. Choice: transcribed literally as a sub-property axiom (`axLinguisticCatalog`). Rating: possible defect in normative text. New.
4. 4.4 propertyRange: "The propertyRange property specifies a constraint on the type of arguments that can be used at the first position of the property". This repeats the propertyDomain text; for a range the second position is meant. Choice: no formal content depends on it (both have domain LexicalSense, range rdfs:Resource). Rating: possible defect in normative text (description copied). New.
5. 2.3: "@prefix skos: <http://www.w3.org/2004/02/skos#>." The SKOS namespace is http://www.w3.org/2004/02/skos/core# (7.2 itself lists "http://www.w3.org/2004/02/skos/core" and the OWL file uses skos/core#). Since 2.3 says external references in the definition blocks use these prefixes, "SubClassOf: skos:Concept" (3.6) and the Concept Set axioms would expand to non-SKOS IRIs. Choice: prefix transcribed verbatim (`conventionPrefixes`); the axioms use symbolic external names (`Ext.skosConcept`), unaffected. Rating: possible defect in normative text (conventions section). New.
6. 3.3 / 3.4: the block says "PropertyChain: sense o reference" while 3.4 says "The chain sense ∘ reference is equivalent to the property denotes". In OWL the first is only an inclusion; equivalence would also force every denotation to come from a sense. Choice: block as chain inclusion; equivalence defined separately (`denotesEquivalence`); `exTroll_chain_vs_equivalence` shows the troll example (denotes without senses) satisfies the first and not the second in its Herbrand model. Rating: narrow (ambiguity). New.
7. 7.1 Lexicon: "language exactly 1 rdfs:Literal" while lime:language has "Range: xsd:language", and the prose says it "has a Literal as a range". Choice: both transcribed; they are compatible (xsd:language values are literals). Rating: narrow (ambiguity). New.
8. 7.2 Lexicalization Set: "lexicalizationModel exactly 1" has no filler class. Choice: unqualified (filler `top`). Rating: narrow (ambiguity). New.
9. 4.2 ontoMapping: "defined as functional and inverse functional, that is in exact 1:1 relationship with a lexical sense". Functional plus inverse functional gives at most one partner each way, not exactly one. Choice: the characteristics as stated (`axOntoMapping`). Rating: narrow (ambiguity). New.
10. 5.3: "This is done by making the frame the target of the correspondsTo property", but correspondsTo has "Range: LexicalEntry or SyntacticArgument". Choice: range as stated; `exKnow_range_conflict` shows the example's frame fails it under the closed-world reading (under OWL, the frame would be inferred to be an entry or an argument). Rating: narrow (example against schema). New.
11. 7.2: "On average, for each element in the ontology there are thus 20/30 = 0.66 lexicalizations." 20/30 rounds to 0.67; 0.66 is the truncation. The WordNet example of 7.5 ("avgSynonymy 1.76" for 206941/117659 = 1.7588) rounds instead. Choice: both conventions defined (`exAvg_066`, `exWordnet_averages`); no rounding rule is stated. Rating: narrow (example). New.
12. 7.1: "void:triples "29"^^xsd:integer" for a listing that has 30 triples; the count is 29 only if the void:triples statement itself is left out (`exLexicon_triples`). Also in 7.1, "dct:language <http://id.loc.gov/vocabulary/iso639-2/en>, <http://lexvo.org/id/iso639-1/eng>" uses two-letter codes under iso639-2 and three-letter codes under iso639-1, unlike the recommendation two paragraphs earlier. Choice: transcribed as printed. Rating: narrow (example). New.
13. 7.2 Percentage: the property is named "percentage" and described as "the percentage of entities", but the formula of Figure 7 is a ratio between 0 and 1. Choice: the formula (`percentageFormula`). Rating: narrow (ambiguity). New.
14. 6.1 terminological relation example: ":phtisis_sense ontolex:reference <http://dbpedia.org/resource/Tuberculosis>" while the entry's sense and the relation's source are ":phthisis_sense". Choice: transcribed as printed (`exPhthisis_as_printed`: phthisis_sense lacks its reference); corrected version conforms (`exPhthisis_corrected`). Other example typos met while transcribing: "odct:language" (3.3), "ontolex_sense :lend_sense" (3.6), "rdf:_1 Swine_node" without colon (5.3), "lexinfo:directObjet" (5.3), "mother_form ontolex:writtenRep" without colon (6.1), "ontolex:ense" and ":Untersuching_sense" (6.2.4), "ontolex:otherForm spiaggia_plural" without colon (8.1); intended forms transcribed except for directObjet and phtisis. Rating: narrow (example). New.
15. 4.4: ":ride_sense1 ... synsem:semArg :subj, :obj" and 9.1 "[] a ontolex:Sense": neither synsem:semArg nor ontolex:Sense is defined (`semArg_undefined`, `sense_class_undefined`). Choice: not transcribed as lemon terms. Rating: narrow (example). New.
16. 10.1: ":financial_assets a skos:Concept; ontolex:lexicalizedSense :financial_assets_lex." The object is a LexicalEntry, but lexicalizedSense has range LexicalSense, so the entry is inferred to be a sense (and the SKOS concept a lexical concept); the written representation "financial assets" has no language tag, against "Range: rdf:langString". The prose before it recommends evokes. Choice: transcribed as printed (`exFinancial_consequences`). Rating: narrow (example). New.
17. 4.2: ":own_ontomap a synsem:OntoMap; synsem:subjOfProp :own_obj; synsem:objOfProp :own_subj." The map has no reference and is linked to no sense, so it says nothing about dbo:owner (`exOwn_reading_empty`). Choice: transcribed as printed. Rating: narrow (example). New.
18. 4.3: complex senses (":launch_sense_ontomap a ontolex:LexicalSense, synsem:OntoMap; ... synsem:submap ...") carry no reference, while LexicalSense has "reference exactly 1 rdfs:Resource". Under OWL this entails an unnamed reference; under the closed-world reading it fails (`exLaunch_violations`). Choice: axiom as stated. Rating: narrow (example against schema). New.
19. 3.1 and later: many listings give lexical entries without forms (":cat a ontolex:Word", ":troll", ":corner"), which is fine under OWL's open world but fails "lexicalForm min 1 Form" read as an integrity condition (`ex31_violations`, `exTroll_violations`). Choice: both readings available; the document's "needs to be associated with at least one form" is read as the closed-world check. Rating: none.
20. 7.1: "Lexvo.org codes should be of the form http://www.lexvo.org/id/iso639-3/xxx", while the Japanese lexicalization set of 7.2 gives `<http://lexvo.org/id/iso639-3/jpn>` (no "www"). Choice: the recommendation is translated as written (`Gaps.DctLanguageRecommended`); `Gaps.exLexSet_language_iris` shows the printed example fails it and the version with "www" satisfies it. Rating: narrow (example against recommendation). New.
