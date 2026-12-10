import Owl2Verify.SemWeb.Full.Skos.ExamplesA

/-!
  Owl2Verify.SemWeb.Full.Skos.ExamplesB
  The worked examples of the SKOS Reference, Sections 9-10 (Examples 40-74) and Appendices B and
  D (Examples 75-90).  Same method as `ExamplesA`.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Skos

/-! ## Section 9: concept collections -/

/-- Example 40 (consistent). -/
def ex40 : Graph :=
  [isA eMyCollection (K .Collection), tr eMyCollection (.skos .member) eX,
   tr eMyCollection (.skos .member) eY, tr eMyCollection (.skos .member) eZ]

/-- The extra triples that complete the model: the members are concepts (the range of
    `skos:member` is a union, so a choice is needed). -/
def xyzConcepts : Graph := [isA eX (K .Concept), isA eY (K .Concept), isA eZ (K .Concept)]

theorem ex40_consistent : Consistent ex40 :=
  consistent_of_closure xyzConcepts 5 (by decide +kernel)

/-- The list `( <X> <Y> <Z> )` with cells numbered from 0. -/
def list41 : Term × Graph := rdfList 0 [eX, eY, eZ]

/-- Example 41 (consistent). -/
def ex41 : Graph :=
  isA eMyOrderedCollection (K .OrderedCollection) ::
    tr eMyOrderedCollection (.skos .memberList) list41.1 :: list41.2

theorem ex41_consistent : Consistent ex41 :=
  consistent_of_closure xyzConcepts 5 (by decide +kernel)

/-- Example 42 (entailment): a collection can be inferred from an ordered collection. -/
def ex42c : Graph :=
  [isA eMyOrderedCollection (K .Collection), tr eMyOrderedCollection (.skos .member) eX,
   tr eMyOrderedCollection (.skos .member) eY, tr eMyOrderedCollection (.skos .member) eZ]

theorem ex42_entails : Entails ex41 ex42c := entails_of_mem_closure 3 (by decide +kernel)

/-- Example 43: two member lists of one ordered collection (premise). -/
def ex43 : Graph :=
  let l1 := rdfList 0 [eA, eB]
  let l2 := rdfList 2 [eX, eY]
  tr eOrderedCollectionResource (.skos .memberList) l1.1 ::
    tr eOrderedCollectionResource (.skos .memberList) l2.1 :: (l1.2 ++ l2.2)

/-- Example 43 (entailment): the "nonsense" graph with a list with two first elements and a
    forked tail (blank nodes 10, 11, 12). -/
def ex43c : Graph :=
  [tr eOrderedCollectionResource (.skos .memberList) (.bnode 10),
   tr (.bnode 10) (.rdf .first) eA, tr (.bnode 10) (.rdf .first) eX,
   tr (.bnode 10) (.rdf .rest) (.bnode 11), tr (.bnode 11) (.rdf .first) eB,
   tr (.bnode 11) (.rdf .rest) (.voc (.rdf .nil)),
   tr (.bnode 10) (.rdf .rest) (.bnode 12), tr (.bnode 12) (.rdf .first) eY,
   tr (.bnode 12) (.rdf .rest) (.voc (.rdf .nil))]

/-- S35 (functional) is a member of the SKOS data model. -/
theorem S35_mem : S35 ∈ skosStatements := by unfold skosStatements; simp

/-- Example 43 (entailment): by S35, the two list heads denote the same resource.  The proof is
    semantic (the closure procedure has no equality reasoning for functional properties). -/
theorem ex43_entails : Entails ex43 ex43c := by
  intro R I hI ⟨A, hA⟩
  have hf : I.ext (I.iV (.rdf .type)) (I.iV (.skos .memberList)) (I.iV (.owl .FunctionalProperty)) :=
    hI.holds S35 S35_mem (isInst (.skos .memberList) (.owl .FunctionalProperty)) (by simp [S35])
  have h0 : I.holdsT A ⟨eOrderedCollectionResource, (Voc.skos .memberList).term, .bnode 0⟩ :=
    hA _ (by simp [ex43, rdfList, tr])
  have h2 : I.holdsT A ⟨eOrderedCollectionResource, (Voc.skos .memberList).term, .bnode 2⟩ :=
    hA _ (by simp [ex43, rdfList, tr])
  have heq : A 2 = A 0 := hI.base.functional _ hf _ _ _ h0 h2 |>.symm
  have f0 : I.holdsT A ⟨.bnode 0, (Voc.rdf .first).term, eA⟩ := hA _ (by simp [ex43, rdfList, tr])
  have r0 : I.holdsT A ⟨.bnode 0, (Voc.rdf .rest).term, .bnode 1⟩ := hA _ (by simp [ex43, rdfList, tr])
  have f1 : I.holdsT A ⟨.bnode 1, (Voc.rdf .first).term, eB⟩ := hA _ (by simp [ex43, rdfList, tr])
  have r1 : I.holdsT A ⟨.bnode 1, (Voc.rdf .rest).term, .voc (.rdf .nil)⟩ :=
    hA _ (by simp [ex43, rdfList, tr])
  have f2 : I.holdsT A ⟨.bnode 2, (Voc.rdf .first).term, eX⟩ := hA _ (by simp [ex43, rdfList, tr])
  have r2 : I.holdsT A ⟨.bnode 2, (Voc.rdf .rest).term, .bnode 3⟩ := hA _ (by simp [ex43, rdfList, tr])
  have f3 : I.holdsT A ⟨.bnode 3, (Voc.rdf .first).term, eY⟩ := hA _ (by simp [ex43, rdfList, tr])
  have r3 : I.holdsT A ⟨.bnode 3, (Voc.rdf .rest).term, .voc (.rdf .nil)⟩ :=
    hA _ (by simp [ex43, rdfList, tr])
  unfold Interp.holdsT at h0 f0 r0 f1 r1 f2 r2 f3 r3
  simp only [Interp.iT] at h0 f0 r0 f1 r1 f2 r2 f3 r3
  rw [heq] at f2 r2
  refine ⟨fun n => if n = 10 then A 0 else if n = 11 then A 1 else A 3, ?_⟩
  intro t ht
  simp only [ex43c, List.mem_cons, List.not_mem_nil, or_false] at ht
  unfold Interp.holdsT
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Interp.iT, tr]
  all_goals first | exact h0 | exact f0 | exact f2 | exact r0 | exact f1 | exact r1 | exact r2 | exact f3 | exact r3

/-- Example 43 (consistent): the identification of the two list heads is a model. -/
def sigma43 (n : Nat) : Term := if n = 2 then .bnode 0 else .bnode n

theorem ex43_consistent : Consistent ex43 :=
  consistent_of_subst sigma43 (stmts := skosStatements)
    (consistent_of_closure
      [isA eA (K .Concept), isA eB (K .Concept), isA eX (K .Concept), isA eY (K .Concept)] 3
      (by decide +kernel))

/-- Example 44 (consistent): a nested collection. -/
def ex44 : Graph :=
  [isA eMyCollection (K .Collection), tr eMyCollection (.skos .member) eA,
   tr eMyCollection (.skos .member) eB, tr eMyCollection (.skos .member) eMyNestedCollection,
   isA eMyNestedCollection (K .Collection), tr eMyNestedCollection (.skos .member) eX,
   tr eMyNestedCollection (.skos .member) eY, tr eMyNestedCollection (.skos .member) eZ]

theorem ex44_consistent : Consistent ex44 :=
  consistent_of_closure
    [isA eA (K .Concept), isA eB (K .Concept), isA eX (K .Concept), isA eY (K .Concept),
     isA eZ (K .Concept)] 3 (by decide +kernel)

/-- Example 45 (not consistent): a collection as the object of `skos:narrower`. -/
def ex45 : Graph := [tr eA (.skos .narrower) eB, isA eB (K .Collection)]
theorem ex45_not_consistent : ¬ Consistent ex45 := not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 46 (not consistent). -/
def ex46 : Graph := [tr eA (.skos .broader) eB, isA eB (K .Collection)]
theorem ex46_not_consistent : ¬ Consistent ex46 := not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 47 (not consistent). -/
def ex47 : Graph := [tr eA (.skos .related) eB, isA eB (K .Collection)]
theorem ex47_not_consistent : ¬ Consistent ex47 := not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 48 (consistent): node labels as collections. -/
def ex48 : Graph :=
  [tr eA (.skos .narrower) eB, tr eA (.skos .narrower) eC, tr eA (.skos .narrower) eD,
   tr eResourceCollection (.rdfs .label) (litL "Resource Collection" "en"),
   tr eResourceCollection (.skos .member) eB, tr eResourceCollection (.skos .member) eC,
   tr eResourceCollection (.skos .member) eD]
theorem ex48_consistent : Consistent ex48 := consistent_of_closure [] 5 (by decide +kernel)

/-! ## Section 10: mapping properties -/

/-- Example 49 (consistent). -/
def ex49 : Graph := [tr eA (.skos .exactMatch) eB]
theorem ex49_consistent : Consistent ex49 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 50 (consistent). -/
def ex50 : Graph := [tr eA (.skos .closeMatch) eB]
theorem ex50_consistent : Consistent ex50 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 51 (consistent). -/
def ex51 : Graph := [tr eA (.skos .broadMatch) eB, tr eA (.skos .relatedMatch) eC]
theorem ex51_consistent : Consistent ex51 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 52 (not consistent). -/
def ex52 : Graph := [tr eA (.skos .exactMatch) eB, tr eA (.skos .broadMatch) eB]
theorem ex52_not_consistent : ¬ Consistent ex52 := not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 53 (not consistent). -/
def ex53 : Graph := [tr eA (.skos .exactMatch) eB, tr eA (.skos .relatedMatch) eB]
theorem ex53_not_consistent : ¬ Consistent ex53 := not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 54 (entailment). -/
theorem ex54_entails :
    Entails [tr eA (.skos .broadMatch) eB]
      [tr eA (.skos .mappingRelation) eB, tr eA (.skos .broader) eB,
       tr eA (.skos .broaderTransitive) eB, tr eA (.skos .semanticRelation) eB,
       isA eA (K .Concept), isA eB (K .Concept)] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Example 55 (entailment). -/
theorem ex55_entails :
    Entails [tr eA (.skos .narrowMatch) eB]
      [tr eA (.skos .mappingRelation) eB, tr eA (.skos .narrower) eB,
       tr eA (.skos .narrowerTransitive) eB, tr eA (.skos .semanticRelation) eB,
       isA eA (K .Concept), isA eB (K .Concept)] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Example 56 (entailment). -/
theorem ex56_entails :
    Entails [tr eA (.skos .relatedMatch) eB]
      [tr eA (.skos .mappingRelation) eB, tr eA (.skos .related) eB,
       tr eA (.skos .semanticRelation) eB, isA eA (K .Concept), isA eB (K .Concept)] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Example 57 (entailment). -/
theorem ex57_entails :
    Entails [tr eA (.skos .exactMatch) eB]
      [tr eA (.skos .closeMatch) eB, tr eA (.skos .mappingRelation) eB,
       tr eA (.skos .semanticRelation) eB, isA eA (K .Concept), isA eB (K .Concept)] :=
  entails_of_mem_closure 5 (by decide +kernel)

/-- Example 58 (consistent): mapping links inside one concept scheme. -/
def ex58 : Graph :=
  [tr eA (.skos .broadMatch) eB, tr eA (.skos .relatedMatch) eC,
   tr eA (.skos .inScheme) eMyScheme, tr eB (.skos .inScheme) eMyScheme,
   tr eC (.skos .inScheme) eMyScheme]
theorem ex58_consistent : Consistent ex58 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 59 (not consistent). -/
def ex59 : Graph := [tr eA (.skos .broadMatch) eB, tr eA (.skos .relatedMatch) eB]
theorem ex59_not_consistent : ¬ Consistent ex59 := not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 60 (not consistent). -/
def ex60 : Graph := [tr eA (.skos .narrowMatch) eB, tr eA (.skos .relatedMatch) eB]
theorem ex60_not_consistent : ¬ Consistent ex60 := not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 61 (not consistent). -/
def ex61 : Graph :=
  [tr eA (.skos .broadMatch) eB, tr eB (.skos .broadMatch) eC, tr eA (.skos .relatedMatch) eC]
theorem ex61_not_consistent : ¬ Consistent ex61 := not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 62 (entailment): `skos:exactMatch` is transitive. -/
theorem ex62_entails :
    Entails [tr eA (.skos .exactMatch) eB, tr eB (.skos .exactMatch) eC]
      [tr eA (.skos .exactMatch) eC] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Example 63 (non-entailment). -/
theorem ex63_not_entails :
    ¬ Entails [tr eA (.skos .broadMatch) eB, tr eB (.skos .broadMatch) eC]
      [tr eA (.skos .broadMatch) eC] :=
  not_entails_of_closure 5 (tr eA (.skos .broadMatch) eC) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Example 64 (non-entailment). -/
theorem ex64_not_entails :
    ¬ Entails [tr eA (.skos .relatedMatch) eB, tr eB (.skos .relatedMatch) eC]
      [tr eA (.skos .relatedMatch) eC] :=
  not_entails_of_closure 5 (tr eA (.skos .relatedMatch) eC) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Example 65 (non-entailment). -/
theorem ex65_not_entails :
    ¬ Entails [tr eA (.skos .closeMatch) eB, tr eB (.skos .closeMatch) eC]
      [tr eA (.skos .closeMatch) eC] :=
  not_entails_of_closure 5 (tr eA (.skos .closeMatch) eC) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Example 66 (consistent): the mapping properties are not irreflexive. -/
def ex66 : Graph :=
  [tr eA (.skos .exactMatch) eA, tr eB (.skos .broadMatch) eB, tr eC (.skos .relatedMatch) eC]
theorem ex66_consistent : Consistent ex66 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 67 (consistent): cycles of `skos:broadMatch`. -/
def ex67 : Graph :=
  [tr eA (.skos .broadMatch) eB, tr eB (.skos .broadMatch) eA, tr eX (.skos .broadMatch) eY,
   tr eY (.skos .broadMatch) eZ, tr eZ (.skos .broadMatch) eX]
theorem ex67_consistent : Consistent ex67 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 68 (consistent): alternative paths of `skos:broadMatch`. -/
def ex68 : Graph :=
  [tr eA (.skos .broadMatch) eB, tr eB (.skos .broadMatch) eC, tr eA (.skos .broadMatch) eC]
theorem ex68_consistent : Consistent ex68 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 69 (entailment): cycles of `skos:exactMatch` and `skos:closeMatch`. -/
theorem ex69_entails :
    Entails [tr eA (.skos .exactMatch) eB]
      [tr eA (.skos .exactMatch) eA, tr eA (.skos .closeMatch) eA] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Example 70 (non-entailment): no sub-property chains involving `skos:exactMatch`. -/
theorem ex70_not_entails :
    ¬ Entails [tr eA (.skos .exactMatch) eB, tr eB (.skos .broadMatch) eC]
      [tr eA (.skos .broadMatch) eC] :=
  not_entails_of_closure 5 (tr eA (.skos .broadMatch) eC) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Example 71 (non-entailment). -/
theorem ex71_not_entails :
    ¬ Entails [tr eA (.skos .exactMatch) eB, tr eB (.skos .relatedMatch) eC]
      [tr eA (.skos .relatedMatch) eC] :=
  not_entails_of_closure 5 (tr eA (.skos .relatedMatch) eC) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Example 72 (non-entailment). -/
theorem ex72_not_entails :
    ¬ Entails [tr eA (.skos .closeMatch) eB, tr eB (.skos .broadMatch) eC]
      [tr eA (.skos .broadMatch) eC] :=
  not_entails_of_closure 5 (tr eA (.skos .broadMatch) eC) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Example 73 (non-entailment). -/
theorem ex73_not_entails :
    ¬ Entails [tr eA (.skos .closeMatch) eB, tr eB (.skos .relatedMatch) eC]
      [tr eA (.skos .relatedMatch) eC] :=
  not_entails_of_closure 5 (tr eA (.skos .relatedMatch) eC) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Example 74 (entailment): the premise graph with `owl:sameAs` between two concepts. -/
def ex74 : Graph :=
  [isA eA (K .Concept), tr eA (.skos .prefLabel) (litL "love" "en"),
   tr eA (.skos .inScheme) eMyScheme,
   isA eB (K .Concept), tr eB (.skos .prefLabel) (litL "adoration" "en"),
   tr eB (.skos .inScheme) eAnotherScheme, ⟨eA, OW .sameAs, eB⟩]

/-- The conclusion of Example 74: both resources carry both labels and both schemes. -/
def ex74c : Graph :=
  [tr eA (.skos .prefLabel) (litL "love" "en"), tr eA (.skos .prefLabel) (litL "adoration" "en"),
   tr eA (.skos .inScheme) eMyScheme, tr eA (.skos .inScheme) eAnotherScheme,
   tr eB (.skos .prefLabel) (litL "love" "en"), tr eB (.skos .prefLabel) (litL "adoration" "en"),
   tr eB (.skos .inScheme) eMyScheme, tr eB (.skos .inScheme) eAnotherScheme]

theorem ex74_entails : Entails ex74 ex74c := entails_of_mem_closure 3 (by decide +kernel)

/-- Example 74 (text): using `owl:sameAs` "does actually lead to an inconsistency with the SKOS
    data model, because both `<A>` and `<B>` now have two preferred lexical labels in the same
    language." -/
theorem ex74_not_consistent : ¬ Consistent ex74 := not_consistent_of_clashes 3 (by decide +kernel)

/-! ## Appendix B: SKOS-XL -/

/-- Example 75 (consistent): an XL label. -/
def ex75 : Graph := [isA eA (KX .Label), ⟨eA, (Voc.xl .literalForm).term, litL "love" "en"⟩]
theorem ex75_consistent_xl : ConsistentWrt xlStatements ex75 :=
  consistent_of_closure [] 5 (by decide +kernel)
theorem ex75_consistent : ConsistentXL ex75 := consistent_of_closure [] 5 (by decide +kernel)

/-- A label with two literal forms. -/
def twoForms (l1 l2 : Term) : Graph :=
  [isA eB (KX .Label), ⟨eB, (Voc.xl .literalForm).term, l1⟩, ⟨eB, (Voc.xl .literalForm).term, l2⟩]

/-- Example 76 (not consistent with the XL data model). -/
def ex76 : Graph := twoForms (lit "love") (lit "adoration")
theorem ex76_not_consistent : ¬ ConsistentWrt xlStatements ex76 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 77 (not consistent). -/
def ex77 : Graph := twoForms (litL "love" "en") (litL "love" "fr")
theorem ex77_not_consistent : ¬ ConsistentWrt xlStatements ex77 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 78 (not consistent). -/
def ex78 : Graph := twoForms (litL "love" "en-GB") (litL "love" "en-US")
theorem ex78_not_consistent : ¬ ConsistentWrt xlStatements ex78 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 79 (not consistent). -/
def ex79 : Graph := twoForms (litL "東" "ja-Hani") (litL "ひがし" "ja-Hira")
theorem ex79_not_consistent : ¬ ConsistentWrt xlStatements ex79 :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Example 80 (non-entailment): equal literal forms do not make labels the same. -/
def ex80 : Graph :=
  [⟨eA, (Voc.xl .literalForm).term, litL "love" "en"⟩, ⟨eB, (Voc.xl .literalForm).term, litL "love" "en"⟩]
theorem ex80_not_entails : ¬ EntailsWrt xlStatements ex80 [⟨eA, OW .sameAs, eB⟩] :=
  not_entails_of_closure 5 ⟨eA, OW .sameAs, eB⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Example 81 (consistent): membership of a label in a concept scheme. -/
def ex81 : Graph :=
  [isA eA (KX .Label), ⟨eA, (Voc.xl .literalForm).term, litL "love" "en"⟩,
   tr eA (.skos .inScheme) eMyScheme]
theorem ex81_consistent : ConsistentXL ex81 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 82 (consistent): the three XL labeling properties. -/
def ex82 : Graph :=
  [⟨eLove, (Voc.xl .prefLabel).term, eA⟩, ⟨eLove, (Voc.xl .altLabel).term, eB⟩,
   ⟨eLove, (Voc.xl .hiddenLabel).term, eC⟩,
   isA eA (KX .Label), ⟨eA, (Voc.xl .literalForm).term, litL "love" "en"⟩,
   isA eB (KX .Label), ⟨eB, (Voc.xl .literalForm).term, litL "adoration" "en"⟩,
   isA eC (KX .Label), ⟨eC, (Voc.xl .literalForm).term, litL "luv" "en"⟩]
theorem ex82_consistent : ConsistentXL ex82 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 83 (entailment): dumbing down XL labels to SKOS labels. -/
theorem ex83_entails :
    EntailsXL ex82 [tr eLove (.skos .prefLabel) (litL "love" "en"),
      tr eLove (.skos .altLabel) (litL "adoration" "en"),
      tr eLove (.skos .hiddenLabel) (litL "luv" "en")] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Example 84 (not consistent with SKOS+XL, consistent with XL alone). -/
def ex84 : Graph :=
  [⟨eLove, (Voc.xl .prefLabel).term, eA⟩, ⟨eLove, (Voc.xl .prefLabel).term, eB⟩,
   ⟨eA, (Voc.xl .literalForm).term, litL "love" "en"⟩,
   ⟨eB, (Voc.xl .literalForm).term, litL "adoration" "en"⟩]
theorem ex84_not_consistent : ¬ ConsistentXL ex84 := not_consistent_of_clashes 3 (by decide +kernel)
theorem ex84_consistent_xl : ConsistentWrt xlStatements ex84 :=
  consistent_of_closure [] 5 (by decide +kernel)

/-- Example 85 (clash between preferred and alternative XL labels). -/
def ex85 : Graph :=
  [⟨eLove, (Voc.xl .prefLabel).term, eA⟩, ⟨eLove, (Voc.xl .altLabel).term, eB⟩,
   ⟨eA, (Voc.xl .literalForm).term, litL "love" "en"⟩,
   ⟨eB, (Voc.xl .literalForm).term, litL "love" "en"⟩]
theorem ex85_not_consistent : ¬ ConsistentXL ex85 := not_consistent_of_clashes 3 (by decide +kernel)
theorem ex85_consistent_xl : ConsistentWrt xlStatements ex85 :=
  consistent_of_closure [] 5 (by decide +kernel)

/-- Example 86 (clash between alternative and hidden XL labels). -/
def ex86 : Graph :=
  [⟨eLove, (Voc.xl .altLabel).term, eA⟩, ⟨eLove, (Voc.xl .hiddenLabel).term, eB⟩,
   ⟨eA, (Voc.xl .literalForm).term, litL "love" "en"⟩,
   ⟨eB, (Voc.xl .literalForm).term, litL "love" "en"⟩]
theorem ex86_not_consistent : ¬ ConsistentXL ex86 := not_consistent_of_clashes 3 (by decide +kernel)
theorem ex86_consistent_xl : ConsistentWrt xlStatements ex86 :=
  consistent_of_closure [] 5 (by decide +kernel)

/-- Example 87 (clash between preferred and hidden XL labels). -/
def ex87 : Graph :=
  [⟨eLove, (Voc.xl .prefLabel).term, eA⟩, ⟨eLove, (Voc.xl .hiddenLabel).term, eB⟩,
   ⟨eA, (Voc.xl .literalForm).term, litL "love" "en"⟩,
   ⟨eB, (Voc.xl .literalForm).term, litL "love" "en"⟩]
theorem ex87_not_consistent : ¬ ConsistentXL ex87 := not_consistent_of_clashes 3 (by decide +kernel)
theorem ex87_consistent_xl : ConsistentWrt xlStatements ex87 :=
  consistent_of_closure [] 5 (by decide +kernel)

/-- Example 88 (consistent): a link between two labels. -/
def ex88 : Graph :=
  [isA eA (KX .Label), ⟨eA, (Voc.xl .literalForm).term, lit "love"⟩,
   isA eB (KX .Label), ⟨eB, (Voc.xl .literalForm).term, lit "adoration"⟩,
   ⟨eA, (Voc.xl .labelRelation).term, eB⟩]
theorem ex88_consistent : ConsistentXL ex88 := consistent_of_closure [] 5 (by decide +kernel)

/-- Example 89 (consistent): a refinement of `skosxl:labelRelation`. -/
def ex89 : Graph :=
  [tr eacronym (.rdfs .subPropertyOf) (KX .labelRelation),
   isA eA (KX .Label), ⟨eA, (Voc.xl .literalForm).term, litL "FAO" "en"⟩,
   isA eB (KX .Label),
   ⟨eB, (Voc.xl .literalForm).term, litL "Food and Agriculture Organization" "en"⟩,
   ⟨eB, eacronym, eA⟩]
theorem ex89_consistent : ConsistentXL ex89 := consistent_of_closure [] 5 (by decide +kernel)

/-! ## Appendix D -/

/-- Example 90 (non-entailment): `skos:broader` is not transitive (Appendix D). -/
theorem ex90_not_entails : ¬ Entails ex34 [tr eA (.skos .broader) eC] := ex34_not_entails

end Owl2Verify.SemWeb.Full.Skos
