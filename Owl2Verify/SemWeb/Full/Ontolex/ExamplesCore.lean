import Owl2Verify.SemWeb.Full.Ontolex.Modules

/-!
  Owl2Verify.SemWeb.Full.Ontolex.ExamplesCore
  The worked examples of Section 3 (Core), transcribed by hand from the Turtle listings, and
  checked against the axioms: entailments by the sound closure (`entails_of_mem_closure`),
  closed-world integrity by `violations`, and the readings of 3.3-3.4.
  All `decide` calls run in the kernel.
-/

namespace Owl2Verify.SemWeb.Full.Ontolex.ExamplesCore

open Owl2Verify.SemWeb.Full.Ontolex
open Term

/-- The rules of the whole ontology. -/
abbrev R : List Rule := rulesOf ontology

/-- Every rule list used below is a sub-list of `R`. -/
theorem R_sub : ∀ r ∈ R, r ∈ rulesOf ontology := fun _ h => h

private abbrev T (x : Term) : Node := Node.t x

/-! ### 3.1 Lexical entries -/

-- Names: :cat 1, :minimum_finance_lease_payments 2, :anti- 3
/-- 3.1: ":cat a ontolex:Word", ":minimum_finance_lease_payments a
    ontolex:MultiwordExpression", ":anti- a ontolex:Affix". -/
def ex31 : Graph :=
  [ty (.n 1) (T Word), ty (.n 2) (T MultiwordExpression), ty (.n 3) (T Affix)]

/-- Each of the three is entailed to be a LexicalEntry (SubClassOf: LexicalEntry). -/
theorem ex31_entries :
    [ty (.n 1) (T LexicalEntry), ty (.n 2) (T LexicalEntry), ty (.n 3) (T LexicalEntry)].all
      (fun t => (closure R 1 ex31).contains t) = true := by decide +kernel

theorem ex31_cat_entry : Entails ontology ex31 (ty (.n 1) (T LexicalEntry)) :=
  entails_of_mem_closure R_sub 1 (by decide +kernel)

/-- The bare listings give entries without forms: under the closed-world reading they
    violate exactly "lexicalForm min 1 Form" (and nothing else). -/
theorem ex31_violations :
    violations ontology (closure R 2 ex31) =
      [.subClass (T LexicalEntry) (.minQ 1 (T lexicalForm) (.named (T Form)))] := by
  decide +kernel

/-! ### 3.2 Forms -/

-- :lex_child 10, :form_child_singular 11, :form_child_plural 12
/-- 3.2 first example (child / children). -/
def exChild : Graph :=
  [ty (.n 10) (T LexicalEntry), tr (.n 10) (T lexicalForm) (.n 11),
   tr (.n 10) (T lexicalForm) (.n 12),
   ty (.n 11) (T Form), tr (.n 11) (T writtenRep) (.lang "child" "en"),
   ty (.n 12) (T Form), tr (.n 12) (T writtenRep) (.lang "children" "en")]

/-- The child example satisfies every axiom under the closed-world reading (after closure). -/
theorem exChild_no_violations : violations ontology (closure R 2 exChild) = [] := by
  decide +kernel

/-- writtenRep is a sub-property of representation: entailed. -/
theorem exChild_representation :
    Entails ontology exChild (tr (.n 11) (T representation) (.lang "child" "en")) :=
  entails_of_mem_closure R_sub 1 (by decide +kernel)

-- :lex_color 13, :form_color 14
/-- 3.2 colour / color: one form with two written representations. -/
def exColor : Graph :=
  [ty (.n 13) (T LexicalEntry), tr (.n 13) (T lexicalForm) (.n 14), ty (.n 14) (T Form),
   tr (.n 14) (T writtenRep) (.lang "colour" "en-GB"),
   tr (.n 14) (T writtenRep) (.lang "color" "en-US")]

theorem exColor_no_violations : violations ontology (closure R 2 exColor) = [] := by
  decide +kernel

-- :lex_privacy 15, :form_privacy 16
/-- 3.2 privacy: two phonetic representations. -/
def exPrivacy : Graph :=
  [ty (.n 15) (T LexicalEntry), tr (.n 15) (T lexicalForm) (.n 16), ty (.n 16) (T Form),
   tr (.n 16) (T writtenRep) (.lang "privacy" "en"),
   tr (.n 16) (T phoneticRep) (.lang "ˈpɹɪv.ə.si" "en-US-fonipa"),
   tr (.n 16) (T phoneticRep) (.lang "ˈpɹaɪ.və.si" "en-GB-fonipa")]

theorem exPrivacy_no_violations : violations ontology (closure R 2 exPrivacy) = [] := by
  decide +kernel

-- :lex_cat 20, :form_cat 21, :lex_marry 22, :form_marry 23, :lex_high 24, :form_high 25
/-- 3.2 cat / marry / high with canonical forms and rdfs:label. -/
def exCanonical : Graph :=
  [ty (.n 20) (T LexicalEntry), ty (.n 20) (T Word), tr (.n 20) (T canonicalForm) (.n 21),
   tr (.n 20) (.e .rdfsLabel) (.lang "cat" "en"),
   ty (.n 21) (T Form), tr (.n 21) (T writtenRep) (.lang "cat" "en"),
   ty (.n 22) (T LexicalEntry), ty (.n 22) (T Word), tr (.n 22) (T canonicalForm) (.n 23),
   tr (.n 22) (.e .rdfsLabel) (.lang "marry" "en"),
   ty (.n 23) (T Form), tr (.n 23) (T writtenRep) (.lang "marry" "en"),
   ty (.n 24) (T LexicalEntry), ty (.n 24) (T Word), tr (.n 24) (T canonicalForm) (.n 25),
   tr (.n 24) (.e .rdfsLabel) (.lang "high" "en"),
   ty (.n 25) (T Form), tr (.n 25) (T writtenRep) (.lang "high" "en")]

/-- canonicalForm is a sub-property of lexicalForm, so "lexicalForm min 1 Form" holds after
    closure: no violations. -/
theorem exCanonical_no_violations : violations ontology (closure R 2 exCanonical) = [] := by
  decide +kernel

/-- Without the closure the "min 1 lexicalForm" condition is violated: the sub-property
    axiom is what makes the example conform. -/
theorem exCanonical_needs_closure :
    (violations ontology exCanonical).contains
      (.subClass (T LexicalEntry) (.minQ 1 (T lexicalForm) (.named (T Form)))) = true := by
  decide +kernel

/-- 3.2 recommendation: "It is recommended to use the rdfs:label property to indicate the
    canonical form in addition to the property canonicalForm": every entry with a canonical
    form carries an rdfs:label equal to a written representation of that form. -/
def labelRecommendation (g : Graph) : Bool :=
  g.all fun t => t.p != T canonicalForm ||
    (objs g (.e .rdfsLabel) t.s).any fun l => (objs g (T writtenRep) t.o).contains l

theorem exCanonical_label_recommendation : labelRecommendation exCanonical = true := by
  decide +kernel

-- :lex_marry 22, :form_marry 23, :form_marries 26
/-- 3.2 otherForm example (marry / marries). -/
def exOtherForm : Graph :=
  [ty (.n 22) (T LexicalEntry), tr (.n 22) (T canonicalForm) (.n 23),
   tr (.n 22) (T otherForm) (.n 26),
   ty (.n 23) (T Form), tr (.n 23) (T writtenRep) (.lang "marry" "en"),
   ty (.n 26) (T Form), tr (.n 26) (T writtenRep) (.lang "marries" "en")]

theorem exOtherForm_no_violations : violations ontology (closure R 2 exOtherForm) = [] := by
  decide +kernel

/-- A second canonical form violates "canonicalForm max 1 Form" and functionality. -/
theorem twoCanonical_violations :
    violations ontology (closure R 2
      [ty (.n 22) (T LexicalEntry), tr (.n 22) (T canonicalForm) (.n 23),
       tr (.n 22) (T canonicalForm) (.n 26),
       tr (.n 23) (T writtenRep) (.lang "marry" "en"),
       tr (.n 26) (T writtenRep) (.lang "marries" "en")]) =
      [.subClass (T LexicalEntry) (.maxQ 1 (T canonicalForm) (.named (T Form))),
       .functional (T canonicalForm)] := by decide +kernel

/-! ### 3.3 Semantics -/

-- :troll 30, dbr:Troll 31, dbr:Internet_troll 32
/-- 3.3 troll: one entry denoting two resources. -/
def exTroll : Graph :=
  [ty (.n 30) (T LexicalEntry), tr (.n 30) (T denotes) (.n 31), tr (.n 30) (T denotes) (.n 32)]

/-- denotes is not functional: two denotations are allowed; the only closed-world violation
    is the missing form. -/
theorem exTroll_violations :
    violations ontology (closure R 2 exTroll) =
      [.subClass (T LexicalEntry) (.minQ 1 (T lexicalForm) (.named (T Form)))] := by
  decide +kernel

/-- The inverse isDenotedBy is entailed. -/
theorem exTroll_isDenotedBy : Entails ontology exTroll (tr (.n 31) (T isDenotedBy) (.n 30)) :=
  entails_of_mem_closure R_sub 1 (by decide +kernel)

/-- The block's "PropertyChain: sense o reference" (an inclusion) and the prose of 3.4 ("The
    chain sense ∘ reference is equivalent to the property denotes") differ: the Herbrand
    interpretation of the troll example, closed under the rules, satisfies every rule axiom
    (in particular the chain axiom) but not the equivalence. -/
theorem exTroll_chain_vs_equivalence :
    (Ax.chain [T sense, T reference] (T denotes)).sat (herb (closure R 2 exTroll)) ∧
    ¬ denotesEquivalence (herb (closure R 2 exTroll)) := by
  constructor
  · exact herb_sat_ruleAx (ont := ontology) (by decide +kernel) _ (by decide +kernel)
      (by decide)
  · intro h
    have := (h (.n 30) (.n 31)).1
      (by show (⟨.n 30, T denotes, .n 31⟩ : Triple) ∈ closure R 2 exTroll; decide +kernel)
    obtain ⟨m, hm, _⟩ := this
    have hno : ∀ t ∈ closure R 2 exTroll, ¬ (t.s = .n 30 ∧ t.p = T sense) := by decide +kernel
    exact hno _ hm ⟨rfl, rfl⟩

/-! ### 3.4 Lexical sense and reference -/

-- :lex_consumption 40, :form_consumption 41, senses 42-45, dbr subjects 46-49,
-- references: Consumption_(ecology) 50, Ingestion 51, Consumption_(economics) 52,
-- Tuberculosis 53, lexinfo:dating 54, lexinfo:old 55
/-- 3.4 consumption: four senses with subjects and references. -/
def exConsumption : Graph :=
  [ty (.n 40) (T LexicalEntry), tr (.n 40) (T canonicalForm) (.n 41),
   tr (.n 40) (T sense) (.n 42), tr (.n 40) (T sense) (.n 43),
   tr (.n 40) (T sense) (.n 44), tr (.n 40) (T sense) (.n 45),
   tr (.n 41) (T writtenRep) (.lang "consumption" "en"),
   ty (.n 42) (T LexicalSense), tr (.n 42) (.e .dctSubject) (.n 46),
   tr (.n 42) (T reference) (.n 50),
   ty (.n 43) (T LexicalSense), tr (.n 43) (.e .dctSubject) (.n 47),
   tr (.n 43) (T reference) (.n 51),
   ty (.n 44) (T LexicalSense), tr (.n 44) (.e .dctSubject) (.n 48),
   tr (.n 44) (T reference) (.n 52),
   ty (.n 45) (T LexicalSense), tr (.n 45) (.e .dctSubject) (.n 49),
   tr (.n 45) (.n 54) (.n 55), tr (.n 45) (T reference) (.n 53)]

/-- The chain sense o reference entails the four denotations (3.4). -/
theorem exConsumption_denotes :
    [tr (.n 40) (T denotes) (.n 50), tr (.n 40) (T denotes) (.n 51),
     tr (.n 40) (T denotes) (.n 52), tr (.n 40) (T denotes) (.n 53)].all
      (fun t => (closure R 1 exConsumption).contains t) = true := by decide +kernel

/-- "The lexical sense has a single lexical entry and a single reference in the ontology":
    after closure (isSenseOf from the inverse), no axiom is violated. -/
theorem exConsumption_no_violations :
    violations ontology (closure R 2 exConsumption) = [] := by decide +kernel

/-- A sense shared by two entries violates inverse functionality of sense and
    "isSenseOf exactly 1 LexicalEntry". -/
theorem sharedSense_violations :
    violations ontology (closure R 2
      [tr (.n 40) (T sense) (.n 42), tr (.n 30) (T sense) (.n 42),
       tr (.n 42) (T reference) (.n 50),
       tr (.n 40) (T lexicalForm) (.n 41), tr (.n 30) (T lexicalForm) (.n 41),
       tr (.n 41) (T writtenRep) (.lang "x" "en")]) =
      [.subClass (T LexicalSense) (.exactQ 1 (T isSenseOf) (.named (T LexicalEntry))),
       .invFunctional (T sense)] := by decide +kernel

/-! ### 3.5 Usage -/

-- :riviere 60, :fleuve 61, :riviere_sense 62, :fleuve_sense 63, dbo:River 64, blanks 1, 2
/-- 3.5 rivière / fleuve. -/
def exUsage : Graph :=
  [ty (.n 60) (T LexicalEntry), tr (.n 60) (T sense) (.n 62),
   ty (.n 61) (T LexicalEntry), tr (.n 61) (T sense) (.n 63),
   tr (.n 62) (T reference) (.n 64), tr (.n 62) (T usage) (.b 1),
   tr (.b 1) (.e .rdfValue) (.lang "A riviere is a river that flows into another river" "en"),
   tr (.n 63) (T reference) (.n 64), tr (.n 63) (T usage) (.b 2),
   tr (.b 2) (.e .rdfValue) (.lang "A fleuve is a river that flows into the sea" "en")]

/-- Two senses with the same reference are allowed; usage gives them LexicalSense type. -/
theorem exUsage_sense_types :
    Entails ontology exUsage (ty (.n 62) (T LexicalSense)) ∧
    Entails ontology exUsage (tr (.n 60) (T denotes) (.n 64)) :=
  ⟨entails_of_mem_closure R_sub 1 (by decide +kernel),
   entails_of_mem_closure R_sub 1 (by decide +kernel)⟩

/-! ### 3.6 Lexical concepts: the WordNet example -/

-- :cat_lex 70, :cat_form 71, :cat_sense 72, dbr:Cat 73, pwn:102124272-n 74
/-- 3.6, the five triples from which the rest of the WordNet example follows: the sense, its
    reference, the lexicalized-sense link, and the concept link. -/
def exCatCore : Graph :=
  [ty (.n 70) (T LexicalEntry), tr (.n 70) (T sense) (.n 72),
   tr (.n 72) (T reference) (.n 73), tr (.n 74) (T lexicalizedSense) (.n 72),
   tr (.n 73) (T concept) (.n 74)]

/-- The other triples of the listing (other than the form, the types and the concept link): -/
def exCatStated : Graph :=
  [tr (.n 70) (T denotes) (.n 73), tr (.n 70) (T evokes) (.n 74),
   tr (.n 72) (T isLexicalizedSenseOf) (.n 74), tr (.n 72) (T isSenseOf) (.n 70),
   tr (.n 73) (T isReferenceOf) (.n 72), tr (.n 73) (T isDenotedBy) (.n 70),
   tr (.n 74) (T isEvokedBy) (.n 70), tr (.n 74) (T isConceptOf) (.n 73),
   ty (.n 72) (T LexicalSense), ty (.n 74) (T LexicalConcept)]

/-- All of them are entailed by the five core triples: the listing is redundant by the
    inverse and chain axioms of 3.3-3.6 (isEvokedBy needs three rounds: inverse of
    lexicalizedSense, chain to evokes, inverse of evokes). -/
theorem exCat_redundant : ∀ t ∈ exCatStated, Entails ontology exCatCore t := by
  intro t ht
  exact entails_of_mem_closure R_sub 3 (by revert t; decide +kernel)

/-- evokes needs the two-step chain sense o isLexicalizedSenseOf after the inverse of
    lexicalizedSense: one round is not enough, two are. -/
theorem exCat_evokes_rounds :
    (closure R 1 exCatCore).contains (tr (.n 70) (T evokes) (.n 74)) = false ∧
    (closure R 2 exCatCore).contains (tr (.n 70) (T evokes) (.n 74)) = true := by
  decide +kernel

/-! ### 3.6 Concept set -/

-- :conceptLexicon 80, :consumption1 81, :consumption2 82, :tuberculosis1 83,
-- dbr:Tuberculosis 53, dbr:Consumption_(Economics) 84, :consumption 85, :tuberculosis 86
/-- 3.6 concept set example (definitions omitted). -/
def exConceptSet : Graph :=
  [ty (.n 80) (T ConceptSet),
   ty (.n 81) (T LexicalConcept), tr (.n 81) (T isConceptOf) (.n 53),
   tr (.n 81) (T isEvokedBy) (.n 85), tr (.n 81) (.e .skosInScheme) (.n 80),
   ty (.n 82) (T LexicalConcept), tr (.n 82) (T isConceptOf) (.n 84),
   tr (.n 82) (T isEvokedBy) (.n 85), tr (.n 82) (.e .skosInScheme) (.n 80),
   ty (.n 83) (T LexicalConcept), tr (.n 83) (T isConceptOf) (.n 53),
   tr (.n 83) (T isEvokedBy) (.n 86), tr (.n 83) (.e .skosInScheme) (.n 80),
   ty (.n 85) (T LexicalEntry), tr (.n 85) (T canonicalForm) (.n 87),
   tr (.n 87) (T writtenRep) (.lang "consumption" "en"),
   ty (.n 86) (T LexicalEntry), tr (.n 86) (T canonicalForm) (.n 88),
   tr (.n 88) (T writtenRep) (.lang "tuberculosis" "en")]

/-- "EquivalentClass: skos:inScheme min 1 LexicalConcept" read as written requires a concept
    set to be *in* a scheme that is a lexical concept; the document's own concept set has
    no outgoing skos:inScheme, so the closed-world check fails exactly on that axiom. -/
theorem exConceptSet_violations :
    violations ontology (closure R 2 exConceptSet) =
      [.equivClass (T ConceptSet) (.minQ 1 (.e .skosInScheme) (.named (T LexicalConcept)))] := by
  decide +kernel

/-- Under the open-world semantics, the axiom as written entails that every concept set is
    itself in some scheme that is a lexical concept. -/
theorem conceptSet_as_written (I : Interp) (h : ∀ a ∈ ontology, a.sat I) (x : I.Δ)
    (hx : I.inst (T ConceptSet) x) :
    ∃ y, I.rel (.e .skosInScheme) x y ∧ I.inst (T LexicalConcept) y := by
  have hax := h (.equivClass (T ConceptSet) (.minQ 1 (.e .skosInScheme)
    (.named (T LexicalConcept)))) (by decide +kernel)
  obtain ⟨l, _, hlen, hall⟩ := (hax x).1 hx
  match l, hlen, hall with
  | [y], _, hall => exact ⟨y, (hall y (List.mem_singleton_self y)).1,
      (hall y (List.mem_singleton_self y)).2⟩
  | [], h, _ => simp at h
  | _ :: _ :: _, h, _ => simp at h

/-- The inverse reading (a concept set has at least one lexical concept in it) holds on the
    example. -/
theorem exConceptSet_inverse_reading :
    (nodesOf exConceptSet).all (fun x => !(exConceptSet.contains (ty x (T ConceptSet))) ||
      exConceptSet.any fun t => t.p == .e .skosInScheme && t.o == x &&
        exConceptSet.contains (ty t.s (T LexicalConcept))) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Ontolex.ExamplesCore
