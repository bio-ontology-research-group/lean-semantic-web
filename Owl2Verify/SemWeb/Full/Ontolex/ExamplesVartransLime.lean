import Owl2Verify.SemWeb.Full.Ontolex.Modules

/-!
  Owl2Verify.SemWeb.Full.Ontolex.ExamplesVartransLime
  The worked examples of Sections 6 (vartrans), 7 (lime), 8.1, 9.1 and 10.1, transcribed by
  hand, and the numbers of the lime examples checked against the formulas of 7.2 and 7.6.
-/

namespace Owl2Verify.SemWeb.Full.Ontolex.ExamplesVartransLime

open Owl2Verify.SemWeb.Full.Ontolex
open Term

private abbrev T (x : Term) : Node := Node.t x

abbrev R : List Rule := rulesOf ontology

theorem R_sub : ∀ r ∈ R, r ∈ rulesOf ontology := fun _ h => h

/-! ### 6.1 Lexical relation: FAO -/

-- :fao 400, :fao_sense 401, :fao_form 402, dbr:Food_and_Agriculture_Organization 403,
-- :food_and_agriculture_organization 404, its sense 405, its form 406,
-- :fao_initialism 407, :initialism 408
/-- 6.1 FAO initialism as a reified lexical relation. -/
def exFao : Graph :=
  [ty (.n 400) (T LexicalEntry), tr (.n 400) (T sense) (.n 401),
   tr (.n 400) (T lexicalForm) (.n 402), tr (.n 401) (T reference) (.n 403),
   ty (.n 404) (T LexicalEntry), tr (.n 404) (T sense) (.n 405),
   tr (.n 404) (T lexicalForm) (.n 406), tr (.n 405) (T reference) (.n 403),
   tr (.n 402) (T writtenRep) (.lang "FAO" "en"),
   tr (.n 406) (T writtenRep) (.lang "Food and Agriculture Organization" "en"),
   ty (.n 407) (T LexicalRelation), tr (.n 407) (T source) (.n 404),
   tr (.n 407) (T target) (.n 400), tr (.n 407) (T category) (.n 408)]

/-- source and target are sub-properties of relates, so the relation relates exactly the two
    entries: the example satisfies "relates exactly 2 ontolex:LexicalEntry" and every other
    axiom. -/
theorem exFao_no_violations : violations ontology (closure R 2 exFao) = [] := by decide +kernel

/-- The two entries also share a reference (6.2.1 "translation as shared reference" uses the
    same machinery). -/
theorem exFao_shared_reference : sharedReference exFao (.n 400) (.n 404) = true := by
  decide +kernel

/-- A third related entry breaks "relates exactly 2". -/
theorem threeRelated_violation :
    (violations ontology (closure R 2 (exFao ++ [tr (.n 407) (T relates) (.n 404),
      tr (.n 407) (T relates) (.n 409), ty (.n 409) (T LexicalEntry),
      tr (.n 409) (T lexicalForm) (.n 402)]))).contains
      (.subClass (T LexicalRelation) (.exactQ 2 (T relates) (.named (T LexicalEntry)))) = true := by
  decide +kernel

/-! ### 6.1 Sense relation: surrogate mother -/

-- :surrogate_mother_lex 410, sense 411, form 412, dbo:surrogate_mother 413, :mother_lex 414,
-- sense 415, form 416, dbo:mother 417, :senseRelation 418, lexinfo:hypernym 419
/-- 6.1 sense relation example ("mother_form" lacks its colon in the listing; transcribed as
    :mother_form). -/
def exSurrogate : Graph :=
  [ty (.n 410) (T LexicalEntry), tr (.n 410) (T sense) (.n 411),
   tr (.n 410) (T canonicalForm) (.n 412), tr (.n 411) (T reference) (.n 413),
   tr (.n 412) (T writtenRep) (.lang "surrogate mother" "en"),
   ty (.n 414) (T LexicalEntry), tr (.n 414) (T sense) (.n 415),
   tr (.n 414) (T canonicalForm) (.n 416), tr (.n 415) (T reference) (.n 417),
   tr (.n 416) (T writtenRep) (.lang "mother" "en"),
   ty (.n 418) (T SenseRelation), tr (.n 418) (T source) (.n 411),
   tr (.n 418) (T target) (.n 415), tr (.n 418) (T category) (.n 419)]

theorem exSurrogate_no_violations : violations ontology (closure R 2 exSurrogate) = [] := by
  decide +kernel

/-! ### 6.1 Terminological relation: phthisis -/

-- :tuberculosis 420, form 421, :tuberculosis_sense 422, dbr:Tuberculosis 423,
-- :phthisis 424, form 425, :phthisis_sense 426, :phtisis_sense (sic) 427,
-- dbr:Medicine 428, :phtisis_diachronic_relation 429, :diachronic 430
/-- 6.1 diachronic variant, transcribed as printed: the reference and subject are attached to
    ":phtisis_sense", a different node from ":phthisis_sense". -/
def exPhthisis : Graph :=
  [ty (.n 420) (T LexicalEntry), tr (.n 420) (T lexicalForm) (.n 421),
   tr (.n 420) (T sense) (.n 422), tr (.n 421) (T writtenRep) (.lang "tuberculosis" "en"),
   tr (.n 422) (T reference) (.n 423),
   ty (.n 424) (T LexicalEntry), tr (.n 424) (T lexicalForm) (.n 425),
   tr (.n 424) (T sense) (.n 426), tr (.n 425) (T writtenRep) (.lang "phthisis" "en"),
   tr (.n 427) (T reference) (.n 423), tr (.n 427) (.e .dctSubject) (.n 428),
   ty (.n 429) (T TerminologicalRelation), tr (.n 429) (T source) (.n 426),
   tr (.n 429) (T target) (.n 422), tr (.n 429) (T category) (.n 430)]

/-- As printed, phthisis_sense has no reference, and the node that has one is not a sense. -/
theorem exPhthisis_as_printed :
    violations ontology (closure R 2 exPhthisis) =
      [.subClass (T LexicalSense) (.exactQ 1 (T reference) .top),
       .domain (T reference) (.union (.named (T LexicalSense)) (.named (T OntoMap)))] := by
  decide +kernel

/-- With the name corrected, the example conforms. -/
theorem exPhthisis_corrected :
    violations ontology (closure R 2 (exPhthisis.map fun t =>
      ⟨if t.s = .n 427 then .n 426 else t.s, t.p, t.o⟩)) = [] := by decide +kernel

/-! ### 6.2.1 Translation as shared reference -/

-- :surrogate_mother 431, sense 432, :madre_de_alquiler 433, sense 434, :leihmutter 435,
-- sense 436, ontology:SurrogateMother 437
def exShared : Graph :=
  [ty (.n 431) (T LexicalEntry), tr (.n 431) (T sense) (.n 432), tr (.n 432) (T reference) (.n 437),
   ty (.n 433) (T LexicalEntry), tr (.n 433) (T sense) (.n 434), tr (.n 434) (T reference) (.n 437),
   ty (.n 435) (T LexicalEntry), tr (.n 435) (T sense) (.n 436), tr (.n 436) (T reference) (.n 437)]

/-- "the corresponding senses of the lexical entries surrogate mother, madre de alquiler and
    Leihmutter are said to be equivalent in that they denote the same class". -/
theorem exShared_pairwise :
    sharedReference exShared (.n 431) (.n 433) = true ∧
    sharedReference exShared (.n 431) (.n 435) = true ∧
    sharedReference exShared (.n 433) (.n 435) = true := by decide +kernel

/-! ### 6.2.2 Translation: reification and the translation property -/

-- :zip_code 440, :zip_code_sense 441, dbo:zipCode 442, :postleitzahl 443,
-- :postleitzahl_sense 444, de-dbpedia:Postleitzahl 445, :trans 446,
-- translation-categories:directEquivalent 447; language IRIs: loc eng 450, lexvo en 451,
-- loc de 452, lexvo de 453
/-- The entries, senses and references shared by both listings of 6.2.2. -/
def zipBase : Graph :=
  [ty (.n 440) (T LexicalEntry), tr (.n 440) (.e .dctLanguage) (.n 450),
   tr (.n 440) (.e .dctLanguage) (.n 451), tr (.n 440) (T sense) (.n 441),
   tr (.n 441) (T reference) (.n 442),
   ty (.n 443) (T LexicalEntry), tr (.n 443) (.e .dctLanguage) (.n 452),
   tr (.n 443) (.e .dctLanguage) (.n 453), tr (.n 443) (T sense) (.n 444),
   tr (.n 444) (T reference) (.n 445)]

/-- First listing: the reified translation. -/
def zipReified : Graph :=
  zipBase ++ [ty (.n 446) (T Translation), tr (.n 446) (T source) (.n 441),
    tr (.n 446) (T target) (.n 444), tr (.n 446) (T category) (.n 447)]

/-- Second listing: "With the translation property, the above example can be replaced". -/
def zipDirect : Graph := zipBase ++ [tr (.n 441) (T translation) (.n 444)]

/-- The two listings express the same pair of senses. -/
theorem zip_same_translation :
    reifiedPairs (closure R 2 zipReified) (T Translation) = [(.n 441, .n 444)] ∧
    directPairs zipDirect (T translation) = [(.n 441, .n 444)] := by decide +kernel

/-- Neither listing alone satisfies the closed-world reading of "regarded as equivalent to the
    reification"; their union does. -/
theorem zip_equivalence_cw :
    translationEquivalenceCW (closure R 2 zipReified) = false ∧
    translationEquivalenceCW (closure R 2 zipDirect) = false ∧
    translationEquivalenceCW (closure R 2 (zipReified ++ zipDirect)) = true := by decide +kernel

/-- "two lexical entries in different languages": the entries of the two senses have
    disjoint language values. -/
theorem zip_different_languages :
    differentLanguages (closure R 2 zipReified) (.n 441) (.n 444) = true := by decide +kernel

/-- "in spite of using having different denotations": the entries do not share a reference. -/
theorem zip_not_shared : sharedReference zipBase (.n 440) (.n 443) = false := by decide +kernel

/-- translation is a sub-property of senseRel. -/
theorem zip_senseRel : Entails ontology zipDirect (tr (.n 441) (T senseRel) (.n 444)) :=
  entails_of_mem_closure R_sub 1 (by decide +kernel)

/-! ### 6.2.3 translatableAs -/

-- :corner 460, :rincón 461, :esquina 462, loc es 454, lexvo es 455
def exCorner : Graph :=
  [ty (.n 460) (T LexicalEntry), tr (.n 460) (.e .dctLanguage) (.n 450),
   tr (.n 460) (.e .dctLanguage) (.n 451),
   ty (.n 461) (T LexicalEntry), tr (.n 461) (.e .dctLanguage) (.n 454),
   tr (.n 461) (.e .dctLanguage) (.n 455),
   ty (.n 462) (T LexicalEntry), tr (.n 462) (.e .dctLanguage) (.n 454),
   tr (.n 462) (.e .dctLanguage) (.n 455),
   tr (.n 460) (T translatableAs) (.n 461), tr (.n 460) (T translatableAs) (.n 462)]

/-- "Characteristics: Symmetric": rincón is translatable as corner. -/
theorem exCorner_symmetric : Entails ontology exCorner (tr (.n 461) (T translatableAs) (.n 460)) :=
  entails_of_mem_closure R_sub 1 (by decide +kernel)

/-- Read literally, "Subproperty of: isSenseOf o translation o sense" makes every entry that is
    translatable as something a lexical sense, and also a lexical entry (domain): in every
    model of the ontology. -/
theorem translatableAs_as_written (I : Interp) (h : ∀ a ∈ ontology, a.sat I) (x y : I.Δ)
    (hxy : I.rel (T translatableAs) x y) :
    I.inst (T LexicalEntry) x ∧ I.inst (T LexicalSense) x := by
  have hd := h (.domain (T translatableAs) (.named (T LexicalEntry))) (by decide +kernel)
  have hc := h (.subPropOfChain (T translatableAs) [T isSenseOf, T translation, T sense])
    (by decide +kernel)
  have hinv := h (.inverse (T sense) (T isSenseOf)) (by decide +kernel)
  have hr := h (.range (T sense) (.named (T LexicalSense))) (by decide +kernel)
  refine ⟨hd x y hxy, ?_⟩
  obtain ⟨m, hm, _⟩ := hc x y hxy
  exact hr m x ((hinv m x).2 hm)

/-- On a graph with senses and a translation, the typed chain sense o translation o
    isSenseOf relates the entries; the chain as written relates nothing; the closed-world
    check of the literal axiom fails. -/
theorem translatableAs_chains :
    (chainPairs (closure R 2 (zipDirect ++ [tr (.n 440) (T translatableAs) (.n 443)]))
        translatableAsTypedChain).contains (.n 440, .n 443) = true ∧
    (chainPairs (closure R 2 (zipDirect ++ [tr (.n 440) (T translatableAs) (.n 443)]))
        [T isSenseOf, T translation, T sense]) = [] ∧
    cwCheck (closure R 2 (zipDirect ++ [tr (.n 440) (T translatableAs) (.n 443)]))
        (.subPropOfChain (T translatableAs) [T isSenseOf, T translation, T sense]) = false := by
  decide +kernel

/-! ### 6.2.4 Translation set -/

-- :study_sense 470, :Studium_sense 471, :t1 472, :ts1 473
def exTransSet : Graph :=
  [ty (.n 472) (T Translation), tr (.n 472) (T source) (.n 470), tr (.n 472) (T target) (.n 471),
   ty (.n 473) (T TranslationSet), tr (.n 473) (T trans) (.n 472),
   tr (.n 473) (.e .dcSource) (.lang "Automatically translated" "en")]

theorem exTransSet_types :
    Entails ontology exTransSet (ty (.n 472) (T LexicoSemanticRelation)) ∧
    Entails ontology exTransSet (tr (.n 472) (T relates) (.n 471)) :=
  ⟨entails_of_mem_closure R_sub 2 (by decide +kernel),
   entails_of_mem_closure R_sub 1 (by decide +kernel)⟩

/-! ### 7.1 Lexicon -/

-- :lexicon 300, :lex_high 301, :lex_cat 302, :lex_marry 303, :lex_intangible_assets 304,
-- :form_high 305, :form_cat 306, :form_marry 307, :form_intangible_assets 308,
-- loc en 310, lexvo eng 311, lexinfo 312, john.mccr.ae 313, lexinfo:Noun 314,
-- lexinfo:Verb 315, lexinfo:Adjective 316
/-- 7.1 second listing, every triple. -/
def exLexicon : Graph :=
  [ty (.n 300) (T Lexicon), tr (.n 300) (T language) (.str "en"),
   tr (.n 300) (.e .dctLanguage) (.n 310), tr (.n 300) (.e .dctLanguage) (.n 311),
   tr (.n 300) (T lexicalEntries) (.int 4), tr (.n 300) (T linguisticCatalog) (.n 312),
   tr (.n 300) (.e .dctDescription) (.lang "This is an example lexicon" "en"),
   tr (.n 300) (.e .dctDescription) (.lang "Questo è un lessico di esempio" "it"),
   tr (.n 300) (.e .dctCreator) (.n 313), tr (.n 300) (.e .voidTriples) (.int 29),
   tr (.n 300) (T entry) (.n 301), tr (.n 300) (T entry) (.n 302),
   tr (.n 300) (T entry) (.n 303), tr (.n 300) (T entry) (.n 304),
   ty (.n 302) (T LexicalEntry), ty (.n 302) (.n 314), tr (.n 302) (T canonicalForm) (.n 306),
   tr (.n 306) (T writtenRep) (.lang "cat" "en"),
   ty (.n 303) (T LexicalEntry), ty (.n 303) (.n 315), tr (.n 303) (T canonicalForm) (.n 307),
   tr (.n 307) (T writtenRep) (.lang "marry" "en"),
   ty (.n 301) (T LexicalEntry), ty (.n 301) (.n 316), tr (.n 301) (T canonicalForm) (.n 305),
   tr (.n 305) (T writtenRep) (.lang "high" "en"),
   ty (.n 304) (T LexicalEntry), ty (.n 304) (.n 314), tr (.n 304) (T canonicalForm) (.n 308),
   tr (.n 308) (T writtenRep) (.lang "intangible assets" "en")]

/-- The lexicon conforms to every axiom (closed world, after closure; the literal
    "SubPropertyOf: voaf:Vocabulary" of linguisticCatalog is satisfied by the triple the
    closure adds). -/
theorem exLexicon_no_violations : violations ontology (closure R 2 exLexicon) = [] := by
  decide +kernel

/-- "lime:lexicalEntries "4"": the lexicon has four distinct entries. -/
theorem exLexicon_lexicalEntries :
    (objs exLexicon (T entry) (.n 300)).length = 4 ∧
    exLexicon.contains (tr (.n 300) (T lexicalEntries) (.int 4)) = true := by decide +kernel

/-- 7.1 consistency of languages: entries and form tags agree with lime:language "en". -/
theorem exLexicon_language_consistent :
    lexiconLanguageConsistent (closure R 1 exLexicon) (.n 300) = true := by decide +kernel

/-- "void:triples "29"": the listing has 30 triples; 29 if the void:triples statement itself
    is not counted (see Observations). -/
theorem exLexicon_triples :
    exLexicon.length = 30 ∧ (exLexicon.filter (·.p != .e .voidTriples)).length = 29 := by
  decide +kernel

/-! ### 7.2 Lexicalization set -/

-- :Lexicalization 320, ontology 321, lexicon 322, lemon/all 323, loc ja 324, lexvo jpn 325
/-- 7.2 Japanese lexicalization set. -/
def exLexSet : Graph :=
  [ty (.n 320) (T LexicalizationSet), tr (.n 320) (T language) (.str "ja"),
   tr (.n 320) (.e .dctLanguage) (.n 324), tr (.n 320) (.e .dctLanguage) (.n 325),
   tr (.n 320) (T lexicalizationModel) (.n 323), tr (.n 320) (T referenceDataset) (.n 321),
   tr (.n 320) (T lexiconDataset) (.n 322), tr (.n 320) (T references) (.int 20),
   tr (.n 320) (T lexicalEntries) (.int 50),
   ty (.n 321) (.e .owlOntology), ty (.n 321) (.e .voafVocabulary), ty (.n 321) (.e .voidDataset),
   tr (.n 321) (.e .voidEntities) (.int 100), tr (.n 321) (.e .voafClassNumber) (.int 60),
   tr (.n 321) (.e .voafPropertyNumber) (.int 40),
   ty (.n 322) (T Lexicon), tr (.n 322) (T language) (.str "ja"),
   tr (.n 322) (.e .dctLanguage) (.n 324), tr (.n 322) (.e .dctLanguage) (.n 325),
   tr (.n 322) (T lexicalEntries) (.int 80)]

/-- The lexicalization-set restrictions hold; the lexicon of the example lists no entry, so
    only "entry min 1 ontolex:LexicalEntry" fails under the closed-world reading. -/
theorem exLexSet_violations :
    violations ontology (closure R 2 exLexSet) =
      [.subClass (T Lexicon) (.minQ 1 (T entry) (.named (T LexicalEntry)))] := by decide +kernel

/-- "Overall, the ontology defines 100 entities and the lexicon 80 lexical entries; however,
    only 20 entities from the target ontology have been associated with a total of 50 lexical
    entries": a relation realising these counts exists within O × L. -/
theorem exLexSet_realizable :
    let Rl := (List.range 50).map fun i => (i % 20, i)
    relWithin Rl (List.range 100) (List.range 80) = true ∧ countA Rl = 20 ∧ countB Rl = 50 ∧
    coverageA Rl (List.range 100) = ⟨20, 100⟩ := by decide +kernel

/-- 7.2 second example: "30 ontology elements ... 20 lexicalizations involving 15 lexical
    entries ... 20/30 = 0.66"; a witness relation with lime:references 20. -/
theorem exAvg_realizable :
    let Rl := (List.range 20).map fun i => (i, i % 15)
    lexStats Rl (List.range 30) = ⟨20, 20, 15, ⟨20, 30⟩, ⟨20, 30⟩⟩ := by decide +kernel

/-- The stated value 0.66 is 20/30 truncated, not rounded, to two digits. -/
theorem exAvg_066 :
    Ratio.truncatesTo ⟨20, 30⟩ 66 2 = true ∧ Ratio.roundsTo ⟨20, 30⟩ 66 2 = false := by decide

/-! ### 7.3 Partitions -/

/-- "lime:references 2000" of the set and "lime:references 50" of the Country partition are
    consistent with `partition_references_le` (a partition is a subset). -/
theorem exPartition_consistent : 50 ≤ 2000 := by decide

/-! ### 7.5 Conceptualization set: WordNet 3.0 -/

/-- "lime:lexicalEntries 155287, lime:concepts 117659, lime:conceptualizations 206941,
    lime:avgAmbiguity 1.33, lime:avgSynonymy 1.76": avgAmbiguity = averageA = 206941/155287
    and avgSynonymy = averageB = 206941/117659 (table of 7.6), both rounded to two digits;
    the second is not the truncation (compare 0.66 above, see Observations). -/
theorem exWordnet_averages :
    Ratio.roundsTo ⟨206941, 155287⟩ 133 2 = true ∧
    Ratio.roundsTo ⟨206941, 117659⟩ 176 2 = true ∧
    Ratio.truncatesTo ⟨206941, 117659⟩ 176 2 = false := by decide

/-! ### 7.6 Relations read off a graph -/

-- :cat_lex 330, :cat_sense 331, dbr:Cat 332, pwn synset 333
def exCatCore : Graph :=
  [ty (.n 330) (T LexicalEntry), tr (.n 330) (T sense) (.n 331),
   tr (.n 331) (T reference) (.n 332), tr (.n 333) (T lexicalizedSense) (.n 331),
   tr (.n 332) (T concept) (.n 333)]

/-- Rlex, Rcon, Rlinks of the WordNet example of 3.6. -/
theorem exCat_relations :
    rlexOf exCatCore = [(.n 332, .n 330)] ∧
    rconOf (closure R 2 exCatCore) = [(.n 330, .n 333)] ∧
    rlinkOf exCatCore = [(.n 332, .n 333)] := by decide +kernel

/-! ### 8.1 Default inheritance -/

-- :spiaggia 480, :spiaggia_lemma 481, :spiaggia_plural 482, lexinfo:gender 483,
-- lexinfo:feminine 484, lexinfo:number 485, singular 486, plural 487
def exSpiaggia : Graph :=
  [ty (.n 480) (T Word), tr (.n 480) (T canonicalForm) (.n 481),
   tr (.n 480) (T otherForm) (.n 482), tr (.n 480) (.n 483) (.n 484),
   tr (.n 481) (T writtenRep) (.lang "spiaggia" "it"), tr (.n 481) (.n 485) (.n 486),
   tr (.n 482) (T writtenRep) (.lang "spiagge" "it"), tr (.n 482) (.n 485) (.n 487)]

/-- "in many languages gender is an entry property for nouns": both forms of spiaggia inherit
    feminine gender by default; their own numbers are kept. -/
theorem exSpiaggia_inherit :
    (inheritToForms [.n 483, .n 485] (closure R 1 exSpiaggia)).contains
        (tr (.n 481) (.n 483) (.n 484)) = true ∧
    (inheritToForms [.n 483, .n 485] (closure R 1 exSpiaggia)).contains
        (tr (.n 482) (.n 483) (.n 484)) = true ∧
    (inheritToForms [.n 483, .n 485] (closure R 1 exSpiaggia)).contains
        (tr (.n 482) (.n 485) (.n 486)) = false := by decide +kernel

/-! ### 9.1 and 10.1 -/

/-- 9.1 example: "[] a ontolex:Sense": no term Sense is defined (see Observations). -/
theorem sense_class_undefined : (Term.all.map Term.name).contains "Sense" = false := by
  decide +kernel

-- :financial_assets 490, :financial_assets_lex 491, :financial_assets_form 492
/-- 10.1 recommended SKOS linking pattern, as printed. -/
def exFinancial : Graph :=
  [ty (.n 490) (.e .skosConcept), tr (.n 490) (T lexicalizedSense) (.n 491),
   ty (.n 491) (T LexicalEntry), tr (.n 491) (T evokes) (.n 490),
   tr (.n 491) (T canonicalForm) (.n 492), tr (.n 492) (T writtenRep) (.str "financial assets")]

/-- The printed pattern links the concept to the *entry* by lexicalizedSense, whose range is
    LexicalSense: the entry is entailed to be a lexical sense, and the concept a lexical
    concept; the untagged written representation fails the rdf:langString range. -/
theorem exFinancial_consequences :
    Entails ontology exFinancial (ty (.n 491) (T LexicalSense)) ∧
    Entails ontology exFinancial (ty (.n 490) (T LexicalConcept)) ∧
    cwCheck exFinancial (.range (T writtenRep) (.dt .langString)) = false :=
  ⟨entails_of_mem_closure R_sub 1 (by decide +kernel),
   entails_of_mem_closure R_sub 1 (by decide +kernel), by decide +kernel⟩

end Owl2Verify.SemWeb.Full.Ontolex.ExamplesVartransLime
