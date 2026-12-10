import Owl2Verify.SemWeb.Full.Skos.Herbrand

/-!
  Owl2Verify.SemWeb.Full.Skos.ExamplesA
  The worked examples of the SKOS Reference, Sections 1-8 (Examples 1-39) plus the unnumbered
  graphs of Sections 1.3-1.5.  Each example is a finite graph (Turtle of the document, with
  `@base <http://example.org/ns/>`); "consistent" is proved by a certificate
  (`consistent_of_closure`), "not consistent" by a clash in the closure
  (`not_consistent_of_clashes`), entailments by membership in the closure
  (`entails_of_mem_closure`) and non-entailments by a certificate that lacks the conclusion
  (`not_entails_of_closure`).  All `decide` calls run in the kernel (`decide +kernel`).
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Skos

/-! ## Names used by the examples (base namespace codes) -/

/-- The local names of the examples' base namespace `<http://example.org/ns/>`; `ex n` is the
    URI with local name `exNames[n]`. -/
def exNames : List String :=
  ["A", "B", "C", "D", "X", "Y", "Z", "MyConcept", "MyScheme", "AnotherConcept",
   "AnotherScheme", "MyClass", "MyResource", "AnotherResource", "Love", "Colour", "Protein",
   "MyCollection", "MyOrderedCollection", "MyNestedCollection", "ResourceCollection",
   "OrderedCollectionResource", "Potassium", "MyNote", "Dog", "Cat", "dogcat", "cause",
   "effect", "MyNotationDatatype", "ChemicalSymbolNotation", "acronym", "S", "title"]

theorem exNames_nodup : exNames.Nodup := by decide

def eA : Term := .ex 0
def eB : Term := .ex 1
def eC : Term := .ex 2
def eD : Term := .ex 3
def eX : Term := .ex 4
def eY : Term := .ex 5
def eZ : Term := .ex 6
def eMyConcept : Term := .ex 7
def eMyScheme : Term := .ex 8
def eAnotherConcept : Term := .ex 9
def eAnotherScheme : Term := .ex 10
def eMyClass : Term := .ex 11
def eMyResource : Term := .ex 12
def eAnotherResource : Term := .ex 13
def eLove : Term := .ex 14
def eColour : Term := .ex 15
def eProtein : Term := .ex 16
def eMyCollection : Term := .ex 17
def eMyOrderedCollection : Term := .ex 18
def eMyNestedCollection : Term := .ex 19
def eResourceCollection : Term := .ex 20
def eOrderedCollectionResource : Term := .ex 21
def ePotassium : Term := .ex 22
def eMyNote : Term := .ex 23
def eDog : Term := .ex 24
def eCat : Term := .ex 25
def edogcat : Term := .ex 26
def ecause : Term := .ex 27
def eeffect : Term := .ex 28
def eMyNotationDatatype : Nat := 29
def eChemicalSymbolNotation : Nat := 30
def eacronym : Term := .ex 31
def eS : Term := .ex 32
def etitle : Term := .ex 33

/-- SKOS vocabulary as a term. -/
def K (v : SkosV) : Term := .voc (.skos v)
/-- SKOS-XL vocabulary as a term. -/
def KX (v : XlV) : Term := .voc (.xl v)
/-- OWL vocabulary as a term. -/
def OW (v : OwlV) : Term := .voc (.owl v)
/-- "x rdf:type c". -/
def isA (x c : Term) : Triple := tr x (.rdf .type) c

/-- Turtle collection `( x1 ... xn )` with blank node cells numbered from `n0`: the head and
    the triples. -/
def rdfList (n0 : Nat) : List Term → Term × Graph
  | [] => (.voc (.rdf .nil), [])
  | x :: xs =>
    let r := rdfList (n0 + 1) xs
    (.bnode n0, tr (.bnode n0) (.rdf .first) x :: tr (.bnode n0) (.rdf .rest) r.1 :: r.2)

/-! ## Section 1: Introduction -/

/-- Section 1.3, first graph: facts about a thesaurus. -/
def ex13a : Graph :=
  [isA eA (K .Concept), tr eA (.skos .prefLabel) (litL "love" "en"),
   tr eA (.skos .altLabel) (litL "adoration" "en"), tr eA (.skos .broader) eB,
   tr eA (.skos .inScheme) eS,
   isA eB (K .Concept), tr eB (.skos .prefLabel) (litL "emotion" "en"),
   tr eB (.skos .altLabel) (litL "feeling" "en"), tr eB (.skos .topConceptOf) eS,
   isA eS (K .ConceptScheme), ⟨eS, etitle, lit "My First Thesaurus"⟩,
   tr eS (.skos .hasTopConcept) eB]

theorem ex13a_consistent : Consistent ex13a :=
  consistent_of_closure [] 3 (by decide +kernel)

/-- Section 1.3, second graph: concepts as individuals next to OWL classes. -/
def ex13b : Graph :=
  [isA eA (K .Concept), tr eA (.skos .prefLabel) (litL "love" "en"), tr eA (.skos .broader) eB,
   isA eB (K .Concept), tr eB (.skos .prefLabel) (litL "emotion" "en"),
   isA eC (OW .Class), tr eC (.rdfs .label) (litL "mammals" "en"),
   tr eC (.rdfs .subClassOf) eD,
   isA eD (OW .Class), tr eD (.rdfs .label) (litL "animals" "en")]

theorem ex13b_consistent : Consistent ex13b :=
  consistent_of_closure [] 3 (by decide +kernel)

/-- Section 1.4: the Dog/Cat graph that is not OWL Full consistent. -/
def exDogCat : Graph :=
  [isA eDog (OW .Class), isA eCat (OW .Class), tr eDog (.owl .disjointWith) eCat,
   isA edogcat eDog, isA edogcat eCat]

theorem exDogCat_not_consistent : ¬ Consistent exDogCat :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Section 1.4: `<dogcat> rdf:type <Dog>, <Cat>` alone is consistent (no disjointness). -/
theorem exDogCat_data_consistent : Consistent [isA edogcat eDog, isA edogcat eCat] :=
  consistent_of_closure [] 3 (by decide +kernel)

/-- Section 1.5: `<A> skos:semanticRelation <B>` entails `<A> rdf:type skos:Concept` and
    `<B> rdf:type skos:Concept`. -/
theorem ex15_semanticRelation_entails :
    Entails [tr eA (.skos .semanticRelation) eB] [isA eA (K .Concept), isA eB (K .Concept)] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Section 1.5: `<A> skos:narrower <B>` entails `<B> skos:broader <A>`. -/
theorem ex15_narrower_entails :
    Entails [tr eA (.skos .narrower) eB] [tr eB (.skos .broader) eA] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Section 1.5: each of the two graphs is consistent with the data model. -/
theorem ex15_consistent :
    Consistent [tr eA (.skos .semanticRelation) eB] ∧ Consistent [tr eA (.skos .narrower) eB] :=
  ⟨consistent_of_closure [] 3 (by decide +kernel), consistent_of_closure [] 3 (by decide +kernel)⟩

/-- Example 1 (Section 1.7.3): `<MyConcept> rdf:type skos:Concept .` -/
def ex1 : Graph := [isA eMyConcept (K .Concept)]
theorem ex1_consistent : Consistent ex1 := consistent_of_closure [] 3 (by decide +kernel)

/-! ## Section 3: the skos:Concept class -/

/-- Example 2 (consistent). -/
def ex2 : Graph := [isA eMyConcept (K .Concept)]
theorem ex2_consistent : Consistent ex2 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 3 (consistent): a concept that is also an OWL class. -/
def ex3 : Graph := [isA eMyConcept (K .Concept), isA eMyConcept (OW .Class)]
theorem ex3_consistent : Consistent ex3 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 4 (consistent): a concept that is also an OWL object property. -/
def ex4 : Graph := [isA eMyConcept (K .Concept), isA eMyConcept (OW .ObjectProperty)]
theorem ex4_consistent : Consistent ex4 := consistent_of_closure [] 3 (by decide +kernel)

/-! ## Section 4: concept schemes -/

/-- Example 5 (consistent). -/
def ex5 : Graph :=
  [isA eMyScheme (K .ConceptScheme), tr eMyScheme (.skos .hasTopConcept) eMyConcept,
   tr eMyConcept (.skos .topConceptOf) eMyScheme, tr eAnotherConcept (.skos .inScheme) eMyScheme]
theorem ex5_consistent : Consistent ex5 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 6 (consistent): a concept in two concept schemes. -/
def ex6 : Graph :=
  [isA eMyScheme (K .ConceptScheme), isA eAnotherScheme (K .ConceptScheme),
   tr eAnotherScheme (.owl .differentFrom) eMyScheme,
   tr eMyConcept (.skos .inScheme) eMyScheme, tr eMyConcept (.skos .inScheme) eAnotherScheme]
theorem ex6_consistent : Consistent ex6 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 7 (consistent): a concept scheme that is also an OWL ontology. -/
def ex7 : Graph :=
  [isA eMyScheme (K .ConceptScheme), isA eMyScheme (OW .Ontology),
   tr eMyConcept (.skos .inScheme) eMyScheme]
theorem ex7_consistent : Consistent ex7 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 8 (consistent): top concept with a broader concept. -/
def ex8 : Graph :=
  [tr eMyScheme (.skos .hasTopConcept) eMyConcept, tr eMyConcept (.skos .broader) eAnotherConcept,
   tr eAnotherConcept (.skos .inScheme) eMyScheme]
theorem ex8_consistent : Consistent ex8 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 9 (non-entailment): links between concepts do not entail scheme containment. -/
def ex9 : Graph := [tr eA (.skos .narrower) eB, tr eA (.skos .inScheme) eMyScheme]
def ex9c : Graph := [tr eB (.skos .inScheme) eMyScheme]
theorem ex9_not_entails : ¬ Entails ex9 ex9c :=
  not_entails_of_closure 3 (tr eB (.skos .inScheme) eMyScheme) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ## Section 5: lexical labels -/

/-- Example 10 (consistent). -/
def ex10 : Graph :=
  [tr eMyResource (.skos .prefLabel) (litL "animals" "en"),
   tr eMyResource (.skos .altLabel) (litL "fauna" "en"),
   tr eMyResource (.skos .hiddenLabel) (litL "aminals" "en"),
   tr eMyResource (.skos .prefLabel) (litL "animaux" "fr"),
   tr eMyResource (.skos .altLabel) (litL "faune" "fr")]
theorem ex10_consistent : Consistent ex10 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 11 (consistent): Japanese in four scripts. -/
def ex11 : Graph :=
  [tr eAnotherResource (.skos .prefLabel) (litL "東" "ja-Hani"),
   tr eAnotherResource (.skos .prefLabel) (litL "ひがし" "ja-Hira"),
   tr eAnotherResource (.skos .altLabel) (litL "あずま" "ja-Hira"),
   tr eAnotherResource (.skos .prefLabel) (litL "ヒガシ" "ja-Kana"),
   tr eAnotherResource (.skos .altLabel) (litL "アズマ" "ja-Kana"),
   tr eAnotherResource (.skos .prefLabel) (litL "higashi" "ja-Latn"),
   tr eAnotherResource (.skos .altLabel) (litL "azuma" "ja-Latn")]
theorem ex11_consistent : Consistent ex11 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 12 (not consistent): two preferred labels with the same language tag. -/
def ex12 : Graph :=
  [tr eLove (.skos .prefLabel) (litL "love" "en"), tr eLove (.skos .prefLabel) (litL "adoration" "en")]
theorem ex12_not_consistent : ¬ Consistent ex12 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 13 (not consistent): clash between preferred and alternative label. -/
def ex13 : Graph :=
  [tr eLove (.skos .prefLabel) (litL "love" "en"), tr eLove (.skos .altLabel) (litL "love" "en")]
theorem ex13_not_consistent : ¬ Consistent ex13 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 14 (not consistent): clash between alternative and hidden label. -/
def ex14 : Graph :=
  [tr eLove (.skos .altLabel) (litL "love" "en"), tr eLove (.skos .hiddenLabel) (litL "love" "en")]
theorem ex14_not_consistent : ¬ Consistent ex14 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 15 (not consistent): clash between preferred and hidden label. -/
def ex15 : Graph :=
  [tr eLove (.skos .prefLabel) (litL "love" "en"), tr eLove (.skos .hiddenLabel) (litL "love" "en")]
theorem ex15_not_consistent : ¬ Consistent ex15 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 16 (consistent): labelling an OWL class. -/
def ex16 : Graph :=
  isA eMyClass (OW .Class) :: ex10.map (fun t => if t.s = eMyResource then ⟨eMyClass, t.p, t.o⟩ else t)
theorem ex16_consistent : Consistent ex16 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 17 (consistent): alternates without preferred. -/
def ex17 : Graph :=
  [tr eLove (.skos .altLabel) (litL "adoration" "en"), tr eLove (.skos .altLabel) (litL "desire" "en")]
theorem ex17_consistent : Consistent ex17 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 18 (consistent): `en`, `en-US`, `en-GB` are different language tags. -/
def ex18 : Graph :=
  [tr eColour (.skos .prefLabel) (litL "color" "en"), tr eColour (.skos .prefLabel) (litL "color" "en-US"),
   tr eColour (.skos .prefLabel) (litL "colour" "en-GB")]
theorem ex18_consistent : Consistent ex18 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 19 (consistent): `en` and `en-GB` do not clash. -/
def ex19 : Graph :=
  [tr eLove (.skos .prefLabel) (litL "love" "en"), tr eLove (.skos .altLabel) (litL "love" "en-GB")]
theorem ex19_consistent : Consistent ex19 := consistent_of_closure [] 3 (by decide +kernel)

/-! ## Section 6: notations -/

/-- Example 20 (consistent): a typed literal as notation. -/
def ex20 : Graph :=
  [tr eMyConcept (.skos .notation) (.typed "303.4833" eMyNotationDatatype)]
theorem ex20_consistent : Consistent ex20 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 21 (consistent): notation and preferred label with the same string. -/
def ex21 : Graph :=
  [tr ePotassium (.skos .prefLabel) (litL "K" "en"),
   tr ePotassium (.skos .notation) (.typed "K" eChemicalSymbolNotation)]
theorem ex21_consistent : Consistent ex21 := consistent_of_closure [] 3 (by decide +kernel)

/-! ## Section 7: documentation properties -/

/-- Example 22 (consistent). -/
def ex22 : Graph := [tr eMyResource (.skos .note) (litL "this is a note" "en")]
theorem ex22_consistent : Consistent ex22 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 23 (consistent). -/
def ex23 : Graph := [tr eMyResource (.skos .note) eMyNote]
theorem ex23_consistent : Consistent ex23 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 24 (consistent): a definition of an OWL class. -/
def ex24 : Graph :=
  [isA eProtein (OW .Class),
   tr eProtein (.skos .definition)
    (litL "A physical entity consisting of a sequence of\namino-acids; a protein monomer; a single polypeptide chain. An\nexample is the EGFR protein." "en")]
theorem ex24_consistent : Consistent ex24 := consistent_of_closure [] 3 (by decide +kernel)

/-! ## Section 8: semantic relations -/

/-- Example 25 (consistent). -/
def ex25 : Graph := [tr eA (.skos .broader) eB, tr eA (.skos .related) eC]
theorem ex25_consistent : Consistent ex25 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 26 (not consistent). -/
def ex26 : Graph := [tr eA (.skos .broader) eB, tr eA (.skos .related) eB]
theorem ex26_not_consistent : ¬ Consistent ex26 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 27 (not consistent): the clash appears only after inference. -/
def ex27 : Graph := [tr eA (.skos .broader) eB, tr eA (.skos .related) eC, tr eB (.skos .broader) eC]
theorem ex27_not_consistent : ¬ Consistent ex27 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 28 (not consistent): the graph obtained by inference from Example 27. -/
def ex28 : Graph := [tr eA (.skos .broaderTransitive) eC, tr eA (.skos .related) eC]
theorem ex28_not_consistent : ¬ Consistent ex28 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 27 entails Example 28 (the document derives one from the other). -/
theorem ex27_entails_ex28 : Entails ex27 ex28 :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Example 29 (not consistent). -/
def ex29 : Graph := [tr eA (.skos .narrower) eB, tr eA (.skos .related) eC, tr eB (.skos .narrower) eC]
theorem ex29_not_consistent : ¬ Consistent ex29 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 30 (entailment): symmetry of `skos:related`. -/
theorem ex30_entails :
    Entails [tr eA (.skos .related) eB] [tr eB (.skos .related) eA] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Example 31 (entailment): non-symmetric sub-properties of `skos:related`. -/
def ex31 : Graph :=
  [isA ecause (OW .ObjectProperty), tr ecause (.rdfs .subPropertyOf) (K .related),
   isA eeffect (OW .ObjectProperty), tr eeffect (.rdfs .subPropertyOf) (K .related),
   tr eeffect (.owl .inverseOf) ecause, ⟨eA, ecause, eB⟩]
def ex31c : Graph :=
  [tr eA (.skos .related) eB, ⟨eB, eeffect, eA⟩, tr eB (.skos .related) eA]
theorem ex31_entails : Entails ex31 ex31c := entails_of_mem_closure 3 (by decide +kernel)
theorem ex31_consistent : Consistent ex31 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 32 (non-entailment): `skos:related` is not transitive. -/
def ex32 : Graph := [tr eA (.skos .related) eB, tr eB (.skos .related) eC]
theorem ex32_not_entails : ¬ Entails ex32 [tr eA (.skos .related) eC] :=
  not_entails_of_closure 3 (tr eA (.skos .related) eC) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Example 33 (consistent): `skos:related` is not irreflexive. -/
def ex33 : Graph := [tr eA (.skos .related) eA]
theorem ex33_consistent : Consistent ex33 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 34 (non-entailment): `skos:broader` is not transitive. -/
def ex34 : Graph := [tr eA (.skos .broader) eB, tr eB (.skos .broader) eC]
theorem ex34_not_entails : ¬ Entails ex34 [tr eA (.skos .broader) eC] :=
  not_entails_of_closure 5 (tr eA (.skos .broader) eC) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Example 35 (entailment): `skos:broaderTransitive`. -/
theorem ex35_entails :
    Entails ex34 [tr eA (.skos .broaderTransitive) eB, tr eB (.skos .broaderTransitive) eC,
      tr eA (.skos .broaderTransitive) eC] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Example 36 (consistent): `skos:broader` is not irreflexive. -/
def ex36 : Graph := [tr eA (.skos .broader) eA]
theorem ex36_consistent : Consistent ex36 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 37 (consistent): a cycle in the hierarchy. -/
def ex37 : Graph := [tr eA (.skos .broader) eB, tr eB (.skos .broader) eA]
theorem ex37_consistent : Consistent ex37 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 38 (consistent): alternate paths. -/
def ex38 : Graph := [tr eA (.skos .broader) eB, tr eA (.skos .broader) eC, tr eB (.skos .broader) eC]
theorem ex38_consistent : Consistent ex38 := consistent_of_closure [] 3 (by decide +kernel)

/-- Example 39 (consistent): alternate paths. -/
def ex39 : Graph :=
  [tr eA (.skos .broader) eB, tr eA (.skos .broader) eC, tr eB (.skos .broader) eD,
   tr eC (.skos .broader) eD]
theorem ex39_consistent : Consistent ex39 := consistent_of_closure [] 5 (by decide +kernel)

end Owl2Verify.SemWeb.Full.Skos
