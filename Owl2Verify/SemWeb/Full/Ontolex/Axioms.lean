import Owl2Verify.SemWeb.Full.Ontolex.Vocab

/-!
  Owl2Verify.SemWeb.Full.Ontolex.Axioms
  The axioms of every definition block of Sections 3-7 ("SubClassOf:", "EquivalentClass:",
  "Domain:", "Range:", "SubPropertyOf:", "InverseOf:", "Characteristics:", "PropertyChain:")
  as data, in document order, one declaration per block.  Section 2.3: "Axioms will be
  paraphrased in natural language"; the paraphrases are read as OWL 2 axioms (the document's
  own reading: "Functional", "InverseFunctional", "min 1", "exactly 1" are OWL terms).
-/

namespace Owl2Verify.SemWeb.Full.Ontolex

/-- Datatypes named in "Range:" lines and in restrictions. -/
inductive DT where
  | langString | literal | boolean | integer | decimal | language
  deriving DecidableEq, Repr

/-- Class expressions as they occur in the blocks.  `top` stands for `rdfs:Resource` and
    `owl:Thing` (modelling note: both are the universal class here); `union` is the
    document's "or"/"OR"; `minQ`, `maxQ`, `exactQ` are the qualified cardinalities
    "p min n C", "p max n C", "p exactly n C"; `only` is "p only C". -/
inductive CE where
  | top
  | named (c : Node)
  | dt (d : DT)
  | union (a b : CE)
  | minQ (n : Nat) (p : Node) (c : CE)
  | maxQ (n : Nat) (p : Node) (c : CE)
  | exactQ (n : Nat) (p : Node) (c : CE)
  | only (p : Node) (c : CE)
  deriving DecidableEq, Repr

instance : Coe Term CE := ⟨fun t => CE.named (Node.t t)⟩

/-- Axioms.  `chain ps p`: "PropertyChain: ps" on the block of p, read as OWL 2
    SubObjectPropertyOf(ObjectPropertyChain(ps) p).  `subPropOfChain p ps`: the line
    "Subproperty of: isSenseOf o translation o sense" of translatableAs (6.2.3), read
    literally (p is a sub-property of the chain; not expressible in OWL 2). -/
inductive Ax where
  | subClass (c : Node) (d : CE)
  | equivClass (c : Node) (d : CE)
  | domain (p : Node) (d : CE)
  | range (p : Node) (d : CE)
  | subProp (p q : Node)
  | inverse (p q : Node)
  | functional (p : Node)
  | invFunctional (p : Node)
  | symmetric (p : Node)
  | chain (ps : List Node) (p : Node)
  | subPropOfChain (p : Node) (ps : List Node)
  deriving DecidableEq, Repr

open Term

private abbrev T (x : Term) : Node := Node.t x
private abbrev E (x : Ext) : Node := Node.e x
private abbrev C (x : Term) : CE := CE.named (Node.t x)
private abbrev CX (x : Ext) : CE := CE.named (Node.e x)

/-! ## 3 Core -/

/-- 3.1 Lexical Entry: "SubClassOf: lexicalForm min 1 Form, canonicalForm max 1 Form,
    semiotics:Expression". -/
def axLexicalEntry : List Ax :=
  [.subClass (T LexicalEntry) (.minQ 1 (T lexicalForm) (C Form)),
   .subClass (T LexicalEntry) (.maxQ 1 (T canonicalForm) (C Form)),
   .subClass (T LexicalEntry) (CX .semioticsExpression)]

/-- 3.1 Word: "SubClassOf: LexicalEntry". -/
def axWord : List Ax := [.subClass (T Word) (C LexicalEntry)]

/-- 3.1 Multiword Expression: "SubClassOf: LexicalEntry". -/
def axMultiwordExpression : List Ax := [.subClass (T MultiwordExpression) (C LexicalEntry)]

/-- 3.1 Affix: "SubClassOf: LexicalEntry". -/
def axAffix : List Ax := [.subClass (T Affix) (C LexicalEntry)]

/-- 3.2 Form: "SubclassOf: writtenRep min 1 rdf:langString". -/
def axForm : List Ax := [.subClass (T Form) (.minQ 1 (T writtenRep) (.dt .langString))]

/-- 3.2 Lexical Form: "Domain: LexicalEntry", "Range: Form". -/
def axLexicalForm : List Ax :=
  [.domain (T lexicalForm) (C LexicalEntry), .range (T lexicalForm) (C Form)]

/-- 3.2 Written Representation: "Domain: Form", "Range: rdf:langString",
    "SubPropertyOf: representation". -/
def axWrittenRep : List Ax :=
  [.domain (T writtenRep) (C Form), .range (T writtenRep) (.dt .langString),
   .subProp (T writtenRep) (T representation)]

/-- 3.2 Phonetic Representation: "Domain: Form", "Range: rdf:langString",
    "SubPropertyOf: representation". -/
def axPhoneticRep : List Ax :=
  [.domain (T phoneticRep) (C Form), .range (T phoneticRep) (.dt .langString),
   .subProp (T phoneticRep) (T representation)]

/-- 3.2 Representation: "Domain: Form", "Range: rdf:langString". -/
def axRepresentation : List Ax :=
  [.domain (T representation) (C Form), .range (T representation) (.dt .langString)]

/-- 3.2 Canonical Form: "Domain: LexicalEntry", "Range: Form", "Characteristics: Functional",
    "SubPropertyOf: lexicalForm". -/
def axCanonicalForm : List Ax :=
  [.domain (T canonicalForm) (C LexicalEntry), .range (T canonicalForm) (C Form),
   .functional (T canonicalForm), .subProp (T canonicalForm) (T lexicalForm)]

/-- 3.2 Other Form: "Domain: LexicalEntry", "Range: Form", "SubPropertyOf: lexicalForm". -/
def axOtherForm : List Ax :=
  [.domain (T otherForm) (C LexicalEntry), .range (T otherForm) (C Form),
   .subProp (T otherForm) (T lexicalForm)]

/-- 3.2 Morphological Pattern: "Domain: LexicalEntry" (no range is given). -/
def axMorphologicalPattern : List Ax := [.domain (T morphologicalPattern) (C LexicalEntry)]

/-- 3.3 Denotes: "Domain: LexicalEntry", "Range: rdfs:Resource",
    "SubPropertyOf: semiotics:denotes", "InverseOf: isDenotedBy",
    "PropertyChain: sense o reference". -/
def axDenotes : List Ax :=
  [.domain (T denotes) (C LexicalEntry), .range (T denotes) .top,
   .subProp (T denotes) (E .semioticsDenotes), .inverse (T denotes) (T isDenotedBy),
   .chain [T sense, T reference] (T denotes)]

/-- 3.4 LexicalSense: "SubClassOf: reference exactly 1 rdfs:Resource; isSenseOf exactly 1
    LexicalEntry, semiotics:Meaning". -/
def axLexicalSense : List Ax :=
  [.subClass (T LexicalSense) (.exactQ 1 (T reference) .top),
   .subClass (T LexicalSense) (.exactQ 1 (T isSenseOf) (C LexicalEntry)),
   .subClass (T LexicalSense) (CX .semioticsMeaning)]

/-- 3.4 Sense: "Domain: LexicalEntry", "Range: LexicalSense", "InverseOf: isSenseOf",
    "Characteristics: Inverse Functional". -/
def axSense : List Ax :=
  [.domain (T sense) (C LexicalEntry), .range (T sense) (C LexicalSense),
   .inverse (T sense) (T isSenseOf), .invFunctional (T sense)]

/-- 3.4 Reference: "Domain: LexicalSense or synsem:OntoMap", "Range: rdfs:Resource",
    "InverseOf: isReferenceOf", "Characteristics: Functional". -/
def axReference : List Ax :=
  [.domain (T reference) (.union (C LexicalSense) (C OntoMap)), .range (T reference) .top,
   .inverse (T reference) (T isReferenceOf), .functional (T reference)]

/-- 3.5 Usage: "Domain: LexicalSense", "Range: rdfs:Resource". -/
def axUsage : List Ax := [.domain (T usage) (C LexicalSense), .range (T usage) .top]

/-- 3.6 Lexical Concept: "SubClassOf: skos:Concept". -/
def axLexicalConcept : List Ax := [.subClass (T LexicalConcept) (CX .skosConcept)]

/-- 3.6 Evokes: "Domain: Lexical Entry", "Range: Lexical Concept", "InverseOf: isEvokedBy",
    "Property Chain: sense o isLexicalizedSenseOf". -/
def axEvokes : List Ax :=
  [.domain (T evokes) (C LexicalEntry), .range (T evokes) (C LexicalConcept),
   .inverse (T evokes) (T isEvokedBy), .chain [T sense, T isLexicalizedSenseOf] (T evokes)]

/-- 3.6 Lexicalized Sense: "Domain: Lexical Concept", "Range: Lexical Sense",
    "InverseOf: isLexicalizedSenseOf". -/
def axLexicalizedSense : List Ax :=
  [.domain (T lexicalizedSense) (C LexicalConcept), .range (T lexicalizedSense) (C LexicalSense),
   .inverse (T lexicalizedSense) (T isLexicalizedSenseOf)]

/-- 3.6 Concept: "Domain: owl:Thing", "Range: Lexical Concept", "InverseOf: isConceptOf". -/
def axConcept : List Ax :=
  [.domain (T concept) .top, .range (T concept) (C LexicalConcept),
   .inverse (T concept) (T isConceptOf)]

/-- 3.6 Concept Set: "SubClassOf: skos:ConceptScheme, void:Dataset",
    "EquivalentClass: skos:inScheme min 1 LexicalConcept" (transcribed as written; see
    Observations). -/
def axConceptSet : List Ax :=
  [.subClass (T ConceptSet) (CX .skosConceptScheme), .subClass (T ConceptSet) (CX .voidDataset),
   .equivClass (T ConceptSet) (.minQ 1 (E .skosInScheme) (C LexicalConcept))]

/-! ## 4 Syntax and Semantics (synsem) -/

/-- 4.1 Syntactic Frame: no axioms in the block. -/
def axSyntacticFrame : List Ax := []

/-- 4.1 Syntactic Behavior: "Domain: ontolex:LexicalEntry", "Range: SyntacticFrame",
    "Characteristics: InverseFunctional". -/
def axSynBehavior : List Ax :=
  [.domain (T synBehavior) (C LexicalEntry), .range (T synBehavior) (C SyntacticFrame),
   .invFunctional (T synBehavior)]

/-- 4.1 Syntactic Argument: no axioms in the block. -/
def axSyntacticArgument : List Ax := []

/-- 4.1 SynArg: "Domain: SyntacticFrame", "Range: SyntacticArgument". -/
def axSynArg : List Ax :=
  [.domain (T synArg) (C SyntacticFrame), .range (T synArg) (C SyntacticArgument)]

/-- 4.2 OntoMap: no axioms in the block. -/
def axOntoMap : List Ax := []

/-- 4.2 ontoMapping: "Domain: OntoMap", "Range: LexicalSense",
    "Characteristics: Functional, InverseFunctional". -/
def axOntoMapping : List Ax :=
  [.domain (T ontoMapping) (C OntoMap), .range (T ontoMapping) (C LexicalSense),
   .functional (T ontoMapping), .invFunctional (T ontoMapping)]

/-- 4.2 ontoCorrespondence: "Domain: OntoMap or LexicalSense", "Range: SyntacticArgument". -/
def axOntoCorrespondence : List Ax :=
  [.domain (T ontoCorrespondence) (.union (C OntoMap) (C LexicalSense)),
   .range (T ontoCorrespondence) (C SyntacticArgument)]

/-- 4.2 Is A: "SubPropertyOf: ontoCorrespondence". -/
def axIsA : List Ax := [.subProp (T isA) (T ontoCorrespondence)]

/-- 4.2 Subject of Property: "SubPropertyOf: ontoCorrespondence". -/
def axSubjOfProp : List Ax := [.subProp (T subjOfProp) (T ontoCorrespondence)]

/-- 4.2 Object of Property: "SubPropertyOf: ontoCorrespondence". -/
def axObjOfProp : List Ax := [.subProp (T objOfProp) (T ontoCorrespondence)]

/-- 4.2 Marker: "Domain: SyntacticArgument", "Range: rdfs:Resource". -/
def axMarker : List Ax := [.domain (T marker) (C SyntacticArgument), .range (T marker) .top]

/-- 4.3 Submap: "Domain: OntoMap", "Range: OntoMap". -/
def axSubmap : List Ax := [.domain (T submap) (C OntoMap), .range (T submap) (C OntoMap)]

/-- 4.3 Optional: "Domain: SyntacticArgument", "Range: xsd:boolean". -/
def axOptional : List Ax :=
  [.domain (T optional) (C SyntacticArgument), .range (T optional) (.dt .boolean)]

/-- 4.4 condition: "Domain: LexicalSense", "Range: rdfs:Resource", "SubPropertyOf: usage". -/
def axCondition : List Ax :=
  [.domain (T condition) (C LexicalSense), .range (T condition) .top,
   .subProp (T condition) (T usage)]

/-- 4.4 propertyDomain: "Domain: LexicalSense", "Range: rdfs:Resource". -/
def axPropertyDomain : List Ax :=
  [.domain (T propertyDomain) (C LexicalSense), .range (T propertyDomain) .top]

/-- 4.4 propertyRange: "Domain: LexicalSense", "Range: rdfs:Resource". -/
def axPropertyRange : List Ax :=
  [.domain (T propertyRange) (C LexicalSense), .range (T propertyRange) .top]

/-! ## 5 Decomposition (decomp) -/

/-- 5.1 Subterm: "Domain: LexicalEntry", "Range: LexicalEntry". -/
def axSubterm : List Ax :=
  [.domain (T subterm) (C LexicalEntry), .range (T subterm) (C LexicalEntry)]

/-- 5.2 Component: no axioms in the block. -/
def axComponent : List Ax := []

/-- 5.2 Constituent: "Domain: LexicalEntry or Component", "Range: Component". -/
def axConstituent : List Ax :=
  [.domain (T constituent) (.union (C LexicalEntry) (C Component)),
   .range (T constituent) (C Component)]

/-- 5.2 Corresponds To: "Domain: Component", "Range: LexicalEntry or SyntacticArgument". -/
def axCorrespondsTo : List Ax :=
  [.domain (T correspondsTo) (C Component),
   .range (T correspondsTo) (.union (C LexicalEntry) (C SyntacticArgument))]

/-! ## 6 Variation and Translation (vartrans) -/

/-- 6.1 lexicalRel: "Domain: ontolex:LexicalEntry", "Range: ontolex:LexicalEntry". -/
def axLexicalRel : List Ax :=
  [.domain (T lexicalRel) (C LexicalEntry), .range (T lexicalRel) (C LexicalEntry)]

/-- 6.1 senseRel: "Domain: ontolex:LexicalSense", "Range: ontolex:LexicalSense". -/
def axSenseRel : List Ax :=
  [.domain (T senseRel) (C LexicalSense), .range (T senseRel) (C LexicalSense)]

/-- The class expression "ontolex:LexicalEntry OR ontolex:LexicalSense OR
    ontolex:LexicalConcept". -/
def entrySenseConcept : CE := .union (C LexicalEntry) (.union (C LexicalSense) (C LexicalConcept))

/-- 6.1 Lexico-Semantic Relation: "subClassOf: relates exactly 2 (ontolex:LexicalEntry OR
    ontolex:LexicalSense OR ontolex:LexicalConcept)". -/
def axLexicoSemanticRelation : List Ax :=
  [.subClass (T LexicoSemanticRelation) (.exactQ 2 (T relates) entrySenseConcept)]

/-- 6.1 relates: "Domain: LexicoSemanticRelation", "Range: ontolex:LexicalEntry OR
    ontolex:LexicalSense OR ontolex:LexicalConcept". -/
def axRelates : List Ax :=
  [.domain (T relates) (C LexicoSemanticRelation), .range (T relates) entrySenseConcept]

/-- 6.1 source: "SubPropertyOf: relates". -/
def axSource : List Ax := [.subProp (T source) (T relates)]

/-- 6.1 target: "SubPropertyOf: relates". -/
def axTarget : List Ax := [.subProp (T target) (T relates)]

/-- 6.1 Lexical Relation: "subClassOf: LexicoSemanticRelation, relates exactly 2
    ontolex:LexicalEntry". -/
def axLexicalRelation : List Ax :=
  [.subClass (T LexicalRelation) (C LexicoSemanticRelation),
   .subClass (T LexicalRelation) (.exactQ 2 (T relates) (C LexicalEntry))]

/-- 6.1 Category: "Domain Lexico-Semantic Relation", "Characteristics: Functional". -/
def axCategory : List Ax :=
  [.domain (T category) (C LexicoSemanticRelation), .functional (T category)]

/-- 6.1 Sense Relation: "subClassOf: LexicoSemanticRelation, relates exactly 2
    ontolex:LexicalSense". -/
def axSenseRelation : List Ax :=
  [.subClass (T SenseRelation) (C LexicoSemanticRelation),
   .subClass (T SenseRelation) (.exactQ 2 (T relates) (C LexicalSense))]

/-- 6.1 Terminological Relation: "SubclassOf: SenseRelation". -/
def axTerminologicalRelation : List Ax := [.subClass (T TerminologicalRelation) (C SenseRelation)]

/-- 6.1 conceptRel: "Domain: ontolex:LexicalConcept", "Range: ontolex:LexicalConcept". -/
def axConceptRel : List Ax :=
  [.domain (T conceptRel) (C LexicalConcept), .range (T conceptRel) (C LexicalConcept)]

/-- 6.1 Conceptual Relation: "subClassOf: LexicoSemanticRelation, relates exactly 2
    ontolex:LexicalConcept". -/
def axConceptualRelation : List Ax :=
  [.subClass (T ConceptualRelation) (C LexicoSemanticRelation),
   .subClass (T ConceptualRelation) (.exactQ 2 (T relates) (C LexicalConcept))]

/-- 6.2.2 Translation: "subClassOf: SenseRelation". -/
def axTranslationClass : List Ax := [.subClass (T Translation) (C SenseRelation)]

/-- 6.2.2 translation: "subPropertyOf: senseRel". -/
def axTranslationProp : List Ax := [.subProp (T translation) (T senseRel)]

/-- 6.2.3 translatableAs: "Domain: ontolex:LexicalEntry", "Range: ontolex:LexicalEntry",
    "Characteristics: Symmetric", "Subproperty of: isSenseOf o translation o sense"
    (the last line transcribed literally; see Observations). -/
def axTranslatableAs : List Ax :=
  [.domain (T translatableAs) (C LexicalEntry), .range (T translatableAs) (C LexicalEntry),
   .symmetric (T translatableAs),
   .subPropOfChain (T translatableAs) [T isSenseOf, T translation, T sense]]

/-- 6.2.4 Translation Set: no axioms in the block. -/
def axTranslationSet : List Ax := []

/-- 6.2.4 trans: "Domain: TranslationSet", "Range: Translation". -/
def axTrans : List Ax := [.domain (T trans) (C TranslationSet), .range (T trans) (C Translation)]

/-! ## 7 Metadata (lime) -/

/-- 7.1 Lexicon: "SubClassOf: entry min 1 ontolex:LexicalEntry, language exactly 1
    rdfs:Literal, void:Dataset". -/
def axLexicon : List Ax :=
  [.subClass (T Lexicon) (.minQ 1 (T entry) (C LexicalEntry)),
   .subClass (T Lexicon) (.exactQ 1 (T language) (.dt .literal)),
   .subClass (T Lexicon) (CX .voidDataset)]

/-- 7.1 Entry: "Domain: Lexicon", "Range: ontolex:LexicalEntry". -/
def axEntry : List Ax := [.domain (T entry) (C Lexicon), .range (T entry) (C LexicalEntry)]

/-- 7.1 Language: "Domain: Lexicon or ontolex:LexicalEntry or ConceptSet or
    LexicalizationSet", "Range: xsd:language". -/
def axLanguage : List Ax :=
  [.domain (T language) (.union (C Lexicon) (.union (C LexicalEntry)
      (.union (C ConceptSet) (C LexicalizationSet)))),
   .range (T language) (.dt .language)]

/-- 7.1 Lexical Entries: "Domain: Lexicon or LexicalizationSet or ConceptualizationSet",
    "Range: xsd:integer". -/
def axLexicalEntries : List Ax :=
  [.domain (T lexicalEntries) (.union (C Lexicon) (.union (C LexicalizationSet)
      (C ConceptualizationSet))),
   .range (T lexicalEntries) (.dt .integer)]

/-- 7.1 Linguistic Catalog: "Domain: Lexicon", "SubPropertyOf: voaf:Vocabulary"
    (voaf:Vocabulary is a class; transcribed literally, see Observations). -/
def axLinguisticCatalog : List Ax :=
  [.domain (T linguisticCatalog) (C Lexicon),
   .subProp (T linguisticCatalog) (E .voafVocabulary)]

/-- 7.2 Lexicalization Set: "SubClassOf: void:Dataset, lexiconDataset max 1 lime:Lexicon,
    referenceDataset exactly 1 void:Dataset, partition only LexicalizationSet,
    lexicalizationModel exactly 1" (the last restriction has no filler: unqualified,
    i.e. filler `top`). -/
def axLexicalizationSet : List Ax :=
  [.subClass (T LexicalizationSet) (CX .voidDataset),
   .subClass (T LexicalizationSet) (.maxQ 1 (T lexiconDataset) (C Lexicon)),
   .subClass (T LexicalizationSet) (.exactQ 1 (T referenceDataset) (CX .voidDataset)),
   .subClass (T LexicalizationSet) (.only (T partition) (C LexicalizationSet)),
   .subClass (T LexicalizationSet) (.exactQ 1 (T lexicalizationModel) .top)]

/-- 7.2 Reference Dataset: "Domain: LexicalizationSet or LexicalLinkset",
    "Range: void:Dataset". -/
def axReferenceDataset : List Ax :=
  [.domain (T referenceDataset) (.union (C LexicalizationSet) (C LexicalLinkset)),
   .range (T referenceDataset) (CX .voidDataset)]

/-- 7.2 Lexicon Dataset: "Domain: LexicalizationSet or ConceptualizationSet",
    "Range: Lexicon". -/
def axLexiconDataset : List Ax :=
  [.domain (T lexiconDataset) (.union (C LexicalizationSet) (C ConceptualizationSet)),
   .range (T lexiconDataset) (C Lexicon)]

/-- 7.2 Lexicalization Model: "Domain: LexicalizationSet", "Range: rdfs:Resource",
    "SubPropertyOf: void:vocabulary". -/
def axLexicalizationModel : List Ax :=
  [.domain (T lexicalizationModel) (C LexicalizationSet), .range (T lexicalizationModel) .top,
   .subProp (T lexicalizationModel) (E .voidVocabulary)]

/-- 7.2 References: "Domain: LexicalizationSet or LexicalLinkset", "Range: xsd:integer". -/
def axReferences : List Ax :=
  [.domain (T references) (.union (C LexicalizationSet) (C LexicalLinkset)),
   .range (T references) (.dt .integer)]

/-- 7.2 Lexicalizations: "Domain: LexicalizationSet", "Range: xsd:integer". -/
def axLexicalizations : List Ax :=
  [.domain (T lexicalizations) (C LexicalizationSet), .range (T lexicalizations) (.dt .integer)]

/-- 7.2 Average Number of Lexicalizations: "Domain: LexicalizationSet",
    "Range: xsd:decimal". -/
def axAvgNumOfLexicalizations : List Ax :=
  [.domain (T avgNumOfLexicalizations) (C LexicalizationSet),
   .range (T avgNumOfLexicalizations) (.dt .decimal)]

/-- 7.2 Percentage: "Domain: LexicalizationSet or LexicalLinkset", "Range: xsd:decimal". -/
def axPercentage : List Ax :=
  [.domain (T percentage) (.union (C LexicalizationSet) (C LexicalLinkset)),
   .range (T percentage) (.dt .decimal)]

/-- 7.3 Partition: "Domain: LexicalizationSet or LexicalLinkset",
    "Range:: LexicalizationSet or LexicalLinkset", "SubPropertyOf: void:subset". -/
def axPartition : List Ax :=
  [.domain (T partition) (.union (C LexicalizationSet) (C LexicalLinkset)),
   .range (T partition) (.union (C LexicalizationSet) (C LexicalLinkset)),
   .subProp (T partition) (E .voidSubset)]

/-- 7.3 Resource Type: "Domain: LexicalizationSet or LexicalLinkset", "Range: rdfs:Class",
    "Characteristics: Functional". -/
def axResourceType : List Ax :=
  [.domain (T resourceType) (.union (C LexicalizationSet) (C LexicalLinkset)),
   .range (T resourceType) (CX .rdfsClass), .functional (T resourceType)]

/-- 7.4 Lexical Linkset: "SubClassOf: void:Linkset, conceptualDataset exactly 1
    ontolex:ConceptSet, referenceDataset exactly 1 void:Dataset, partition only
    LexicalLinkset". -/
def axLexicalLinkset : List Ax :=
  [.subClass (T LexicalLinkset) (CX .voidLinkset),
   .subClass (T LexicalLinkset) (.exactQ 1 (T conceptualDataset) (C ConceptSet)),
   .subClass (T LexicalLinkset) (.exactQ 1 (T referenceDataset) (CX .voidDataset)),
   .subClass (T LexicalLinkset) (.only (T partition) (C LexicalLinkset))]

/-- 7.4 Conceptual Dataset: "Domain: LexicalLinkset or ConceptualizationSet",
    "Range: ontolex:ConceptSet". -/
def axConceptualDataset : List Ax :=
  [.domain (T conceptualDataset) (.union (C LexicalLinkset) (C ConceptualizationSet)),
   .range (T conceptualDataset) (C ConceptSet)]

/-- 7.4 Concepts: "Domain: ontolex:ConceptSet or LexicalLinkset or ConceptualizationSet",
    "Range: xsd:integer". -/
def axConcepts : List Ax :=
  [.domain (T concepts) (.union (C ConceptSet) (.union (C LexicalLinkset)
      (C ConceptualizationSet))),
   .range (T concepts) (.dt .integer)]

/-- 7.4 Links: "Domain: LexicalLinkset", "Range: xsd:integer". -/
def axLinks : List Ax := [.domain (T links) (C LexicalLinkset), .range (T links) (.dt .integer)]

/-- 7.4 Average Number of Links: "Domain: LexicalLinkset", "Range: xsd:decimal". -/
def axAvgNumOfLinks : List Ax :=
  [.domain (T avgNumOfLinks) (C LexicalLinkset), .range (T avgNumOfLinks) (.dt .decimal)]

/-- 7.5 Conceptualization Set: "SubClassOf: void:Dataset, lexiconDataset exactly 1 Lexicon,
    conceptualDataset exactly 1 ontolex:ConceptSet". -/
def axConceptualizationSet : List Ax :=
  [.subClass (T ConceptualizationSet) (CX .voidDataset),
   .subClass (T ConceptualizationSet) (.exactQ 1 (T lexiconDataset) (C Lexicon)),
   .subClass (T ConceptualizationSet) (.exactQ 1 (T conceptualDataset) (C ConceptSet))]

/-- 7.5 Conceptualizations: "Domain: ConceptualizationSet", "Range: xsd:integer". -/
def axConceptualizations : List Ax :=
  [.domain (T conceptualizations) (C ConceptualizationSet),
   .range (T conceptualizations) (.dt .integer)]

/-- 7.5 Average Ambiguity: "Domain: ConceptualizationSet", "Range: xsd:decimal". -/
def axAvgAmbiguity : List Ax :=
  [.domain (T avgAmbiguity) (C ConceptualizationSet), .range (T avgAmbiguity) (.dt .decimal)]

/-- 7.5 Average Synonymy: "Domain: ConceptualizationSet", "Range: xsd:decimal". -/
def axAvgSynonymy : List Ax :=
  [.domain (T avgSynonymy) (C ConceptualizationSet), .range (T avgSynonymy) (.dt .decimal)]

/-! ## The whole ontology -/

/-- The axioms of each term's definition block (the six inverse properties have no block:
    their axioms are the "InverseOf:" lines of their partners). -/
def Term.axioms : Term → List Ax
  | .LexicalEntry => axLexicalEntry | .Word => axWord
  | .MultiwordExpression => axMultiwordExpression | .Affix => axAffix | .Form => axForm
  | .lexicalForm => axLexicalForm | .writtenRep => axWrittenRep | .phoneticRep => axPhoneticRep
  | .representation => axRepresentation | .canonicalForm => axCanonicalForm
  | .otherForm => axOtherForm | .morphologicalPattern => axMorphologicalPattern
  | .denotes => axDenotes | .isDenotedBy => [] | .LexicalSense => axLexicalSense
  | .sense => axSense | .isSenseOf => [] | .reference => axReference | .isReferenceOf => []
  | .usage => axUsage | .LexicalConcept => axLexicalConcept | .evokes => axEvokes
  | .isEvokedBy => [] | .lexicalizedSense => axLexicalizedSense | .isLexicalizedSenseOf => []
  | .concept => axConcept | .isConceptOf => [] | .ConceptSet => axConceptSet
  | .SyntacticFrame => axSyntacticFrame | .synBehavior => axSynBehavior
  | .SyntacticArgument => axSyntacticArgument | .synArg => axSynArg | .OntoMap => axOntoMap
  | .ontoMapping => axOntoMapping | .ontoCorrespondence => axOntoCorrespondence
  | .isA => axIsA | .subjOfProp => axSubjOfProp | .objOfProp => axObjOfProp
  | .marker => axMarker | .submap => axSubmap | .optional => axOptional
  | .condition => axCondition | .propertyDomain => axPropertyDomain
  | .propertyRange => axPropertyRange | .subterm => axSubterm | .Component => axComponent
  | .constituent => axConstituent | .correspondsTo => axCorrespondsTo
  | .lexicalRel => axLexicalRel | .senseRel => axSenseRel
  | .LexicoSemanticRelation => axLexicoSemanticRelation | .relates => axRelates
  | .source => axSource | .target => axTarget | .LexicalRelation => axLexicalRelation
  | .category => axCategory | .SenseRelation => axSenseRelation
  | .TerminologicalRelation => axTerminologicalRelation | .conceptRel => axConceptRel
  | .ConceptualRelation => axConceptualRelation | .Translation => axTranslationClass
  | .translation => axTranslationProp | .translatableAs => axTranslatableAs
  | .TranslationSet => axTranslationSet | .trans => axTrans | .Lexicon => axLexicon
  | .entry => axEntry | .language => axLanguage | .lexicalEntries => axLexicalEntries
  | .linguisticCatalog => axLinguisticCatalog | .LexicalizationSet => axLexicalizationSet
  | .referenceDataset => axReferenceDataset | .lexiconDataset => axLexiconDataset
  | .lexicalizationModel => axLexicalizationModel | .references => axReferences
  | .lexicalizations => axLexicalizations
  | .avgNumOfLexicalizations => axAvgNumOfLexicalizations | .percentage => axPercentage
  | .partition => axPartition | .resourceType => axResourceType
  | .LexicalLinkset => axLexicalLinkset | .conceptualDataset => axConceptualDataset
  | .concepts => axConcepts | .links => axLinks | .avgNumOfLinks => axAvgNumOfLinks
  | .ConceptualizationSet => axConceptualizationSet
  | .conceptualizations => axConceptualizations | .avgAmbiguity => axAvgAmbiguity
  | .avgSynonymy => axAvgSynonymy

/-- The OntoLex-lemon ontology: the axioms of all definition blocks of Sections 3-7, in
    document order. -/
def ontology : List Ax := Term.all.flatMap Term.axioms

/-- 176 axioms in all (counted from the blocks above). -/
theorem ontology_length : ontology.length = 176 := by decide +kernel

/-- Classes and properties with an empty block: SyntacticFrame, SyntacticArgument, OntoMap,
    Component, TranslationSet, and the six inverse properties. -/
theorem empty_blocks :
    Term.all.filter (fun t => t.axioms.isEmpty) =
      [.isDenotedBy, .isSenseOf, .isReferenceOf, .isEvokedBy, .isLexicalizedSenseOf,
       .isConceptOf, .SyntacticFrame, .SyntacticArgument, .OntoMap, .Component,
       .TranslationSet] := by decide +kernel

/-- Every axiom of a block mentions the term of the block (as subject class or property). -/
def Ax.about : Ax → Node
  | .subClass c _ | .equivClass c _ => c
  | .domain p _ | .range p _ | .subProp p _ | .inverse p _ | .functional p
  | .invFunctional p | .symmetric p | .chain _ p | .subPropOfChain p _ => p

theorem axioms_about_own_term :
    Term.all.all (fun t => t.axioms.all (fun a => a.about == Node.t t)) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Ontolex
