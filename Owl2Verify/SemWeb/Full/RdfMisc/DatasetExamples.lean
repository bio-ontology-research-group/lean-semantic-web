import Owl2Verify.SemWeb.Full.RdfMisc.DatasetModels

/-!
  Owl2Verify.SemWeb.Full.RdfMisc.DatasetExamples

  The worked examples 1-24 of "RDF 1.1: On Semantics of RDF Datasets", each stated against
  the semantics of the section it illustrates, with the verdict the note gives.  Positive
  verdicts are proved for every regime when the note's argument does not need a vocabulary,
  otherwise for `rdfsIntRegime`; negative verdicts are proved with an explicit counter-model.
  TriG is written out by hand as `Dataset` values (`[]` and `_:b` are blank node 0).
-/

namespace Owl2Verify.SemWeb.Full.RdfMisc

/-! ## 3.1 Examples 1-5 -/

/-- Example 1. -/
def ex1 : Dataset := ⟨gr [(ex "s", ex "p", ex "o")], [(exN "g1", gr [(ex "a", ex "b", ex "c")])]⟩
/-- Example 2. -/
def ex2 : Dataset := .ofGraph (gr [(ex "s", ex "p", ex "o"), (ex "a", ex "b", ex "c")])
/-- Example 3. -/
def ex3 : Dataset := ⟨[], [(exN "g2", gr [(ex "x", ex "y", ex "z")])]⟩
/-- Example 4. -/
def ex4 : Dataset :=
  ⟨[⟨exN "g1", exN "author", exN "Bob"⟩, ⟨exN "g1", exN "created", .lit ⟨"2013-09-17", xsdDate, none⟩⟩],
   [(exN "g1", gr [(ex "a", ex "b", ex "c")])]⟩
/-- Example 5. -/
def ex5 : Dataset :=
  ⟨[⟨exN "g1", exN "author", exN "Bob"⟩, ⟨exN "g1", exN "created", .lit ⟨"2013-09-17", xsdDate, none⟩⟩],
   [(exN "g1", gr [(ex "x", ex "y", ex "z")])]⟩

/-- 3.1.2: Example 1 "does not dataset-entail" Example 2 (simple entailment). -/
theorem ex1_not_ex2 : ¬ (noMeaningSem simpleRegime).Entails ex1 ex2 := by
  intro h
  have := h ⟨factI [(ex "s", ex "p", ex "o")], trivial⟩
    ((factI_gr _ _).2 (by decide))
  exact absurd ((factI_gr _ _).1 this) (by decide)

/-- 3.1.2: Example 1 "dataset-entails" Example 3 (every regime). -/
theorem ex1_ex3 (E : Regime) : (noMeaningSem E).Entails ex1 ex3 :=
  fun I _ => graphTrue_nil I.1

/-- 3.1.2: Example 4 dataset-entails Example 5 (every regime). -/
theorem ex4_ex5 (E : Regime) : (noMeaningSem E).Entails ex4 ex5 := fun _ h => h

/-! ## 3.2 Examples 6-8 -/

/-- Example 6. -/
def ex6 : Dataset := ex1
/-- Example 7. -/
def ex7 : Dataset := ex2

/-- 3.2.3: Example 6 dataset-entails Example 7, union version (every regime). -/
theorem ex6_ex7_union (E : Regime) : (unionSem E).Entails ex6 ex7 := by
  have h : ex6.union = ex7.union := by decide
  intro I hI
  show graphTrue I.1 ex7.union
  rw [← h]; exact hI

/-- 3.2.3: Example 6 dataset-entails Example 7, merge version (every regime). -/
theorem ex6_ex7_merge (E : Regime) : (mergeSem E).Entails ex6 ex7 := by
  have h : mergeGraphs ex6.graphs = mergeGraphs ex7.graphs := by decide
  intro I hI
  rw [mergeSem_iff] at hI ⊢
  rw [← h]; exact hI

/-- Example 8. -/
def ex8 : Dataset :=
  ⟨[], [(exN "g1", gr [(ex "age", rdfsRange, xsdInteger)]),
        (exN "g2", [⟨exN "bob", exN "age", strLit "twenty"⟩])]⟩

/-- 3.2.3: "the following RDF dataset is RDFS-dataset-inconsistent" (Example 8), merge
    version. -/
theorem ex8_merge_inconsistent : (mergeSem rdfsIntRegime).Inconsistent ex8 := by
  rintro ⟨⟨I, hI⟩, _, h⟩
  obtain ⟨_, _, _, _, hrange, vi, vs, hdis, _, _, hint, hstr, _⟩ := hI
  obtain ⟨A1, h1⟩ := h _ (List.mem_cons_self ..)
  obtain ⟨A2, h2⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have t1 := (tripleTrue_iri I A1.1 _ _ _).1 (h1 _ (List.mem_cons_self ..))
  obtain ⟨v, hv, _, hE⟩ := (tripleTrue_lit I A2.1 _ _ _).1 (h2 _ (List.mem_cons_self ..))
  rw [hstr] at hv
  cases hv
  obtain ⟨n, hn⟩ := (hint _).1 (hrange _ _ t1.2 _ _ hE)
  exact hdis n _ hn.symm

/-- Example 8, union version (union truth implies merge truth). -/
theorem ex8_union_inconsistent : (unionSem rdfsIntRegime).Inconsistent ex8 :=
  fun ⟨I, h⟩ => ex8_merge_inconsistent ⟨I, union_implies_merge _ I _ h⟩

/-! ## 3.3 Examples 9-14 -/

/-- Example 9. -/
def ex9 : Dataset :=
  ⟨[], [(exN "g1", gr [(ex "a", ex "b", ex "c")]), (exN "g2", gr [(ex "x", ex "y", ex "z")])]⟩
/-- Example 10. -/
def ex10 : Dataset :=
  ⟨[], [(.bnode 0, gr [(ex "a", ex "b", ex "c")]), (exN "g2", gr [(ex "x", ex "y", ex "z")])]⟩
/-- Example 11. -/
def ex11 : Dataset :=
  ⟨[], [(exN "g1", [⟨.bnode 0, exN "b", exN "c"⟩]), (exN "g2", gr [(ex "x", ex "y", ex "z")])]⟩
/-- Example 12. -/
def ex12 : Dataset := ⟨[], [(exN "g1", [])]⟩

/-- 3.3.2: Example 9 "dataset-entails" Example 10 (every regime). -/
theorem ex9_ex10 (E : Regime) : (pairSem E).Entails ex9 ex10 := by
  intro J ⟨A, _, hn⟩
  refine ⟨⟨fun _ => J.quote (.bnode 0, gr [(ex "a", ex "b", ex "c")]), fun _ => J.quote_ir _⟩,
    graphTrueA_nil _ _, ?_⟩
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · rfl
  · rw [List.mem_singleton.1 hp]
    exact hn _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))

/-- The pair model for Example 9: `ex:g1`, `ex:g2` denote their pairs. -/
def ex9Names : List (String × Graph) :=
  [(ex "g1", gr [(ex "a", ex "b", ex "c")]), (ex "g2", gr [(ex "x", ex "y", ex "z")])]

def ex9Model : PairInterp simpleRegime := pairModel simpleRegime [] ex9Names trivial

theorem ex9Model_sat : (pairSem simpleRegime).sat ex9Model ex9 := by
  refine ⟨⟨fun _ => .iri "", fun _ => trivial⟩, graphTrueA_nil _ _, ?_⟩
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · rfl
  · rw [List.mem_singleton.1 hp]; rfl

/-- In the pair model, `ex:g1` denotes the pair of Example 9. -/
theorem ex9Model_g1 (A : Nat → ex9Model.I.U) :
    den ex9Model.I A (exN "g1") = some (quoteMU (exN "g1", gr [(ex "a", ex "b", ex "c")])) := rfl

/-- 3.3.2: Example 9 "does not dataset-entail" Example 11 (simple entailment). -/
theorem ex9_not_ex11 : ¬ (pairSem simpleRegime).Entails ex9 ex11 := by
  intro h
  obtain ⟨A, _, hn⟩ := h ex9Model ex9Model_sat
  have h1 := hn _ (List.mem_cons_self ..)
  rw [ex9Model_g1] at h1
  have h2 := (ex9Model.quote_inj _ _ (Option.some.inj h1)).2
  exact absurd ((h2 ⟨exN "a", exN "b", exN "c"⟩).1 (List.mem_singleton.2 rfl)) (by decide)

/-- 3.3.2: Example 9 does not dataset-entail Example 12 (simple entailment). -/
theorem ex9_not_ex12 : ¬ (pairSem simpleRegime).Entails ex9 ex12 := by
  intro h
  obtain ⟨A, _, hn⟩ := h ex9Model ex9Model_sat
  have h1 := hn _ (List.mem_cons_self ..)
  rw [ex9Model_g1] at h1
  have h2 := (ex9Model.quote_inj _ _ (Option.some.inj h1)).2
  exact absurd ((h2 ⟨exN "a", exN "b", exN "c"⟩).1 (List.mem_singleton.2 rfl)) (by decide)

/-- Example 13. -/
def ex13 : Dataset :=
  ⟨gr [(ex "age", rdfsRange, xsdInteger), (ex "me", ex "age", ex "g1")],
   [(exN "g1", gr [(ex "s", ex "p", ex "o")])]⟩

/-- 3.3.2: Example 13 is "RDFS-dataset-inconsistent": `ex:g1` must denote both an integer
    (range) and the pair, which is not a literal value. -/
theorem ex13_inconsistent : (pairSem rdfsIntRegime).Inconsistent ex13 := by
  rintro ⟨J, A, hdg, hn⟩
  obtain ⟨_, _, _, _, hrange, vi, vs, _, hlv, _, hint, _, _⟩ := J.isE
  have t1 := (tripleTrue_iri J.I A.1 _ _ _).1 (hdg _ (List.mem_cons_self ..))
  have t2 := (tripleTrue_iri J.I A.1 _ _ _).1
    (hdg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hq := hn _ (List.mem_cons_self ..)
  simp only [den, Option.some.injEq] at hq
  obtain ⟨n, hn'⟩ := (hint _).1 (hrange _ _ t1.2 _ _ t2.2)
  have := hlv n
  rw [← hn', hq] at this
  exact J.quote_not_lv _ this

/-- Example 14 (no verdict is stated in the note; kept as data). -/
def ex14 : Dataset :=
  ⟨[⟨exN "g1", exN "published", .lit ⟨"2013-08-26", xsdDate, none⟩⟩,
    ⟨exN "g1", exN "hasNextVersion", exN "g2"⟩],
   [(exN "g1", gr [(ex "s1", ex "p1", ex "o1"), (ex "s2", ex "p2", ex "o2")]),
    (exN "g2", gr [(ex "s1", ex "p1", ex "o1")])]⟩

/-- The blank-name vacuity (Observations) on the note's own Example 10: even the EMPTY
    dataset entails `_:b { ex:a ex:b ex:c }`. -/
theorem empty_entails_blank_pair (E : Regime) :
    (pairSem E).Entails ⟨[], []⟩ ⟨[], [(.bnode 0, gr [(ex "a", ex "b", ex "c")])]⟩ :=
  pair_blank_name_vacuous E _ 0 _

/-! ## 3.4 Examples 15-18 -/

def g15a : Graph := gr [(ex "YoutubeEmployee", rdfsSubClassOf, ex "GoogleEmployee"),
  (ex "steveChen", rdfType, ex "YoutubeEmployee")]
def g15b : Graph := gr [(ex "chadHurley", rdfType, ex "YoutubeEmployee")]

/-- Example 15. -/
def ex15 : Dataset := ⟨[], [(exN "g1", g15a), (exN "g2", g15b)]⟩
/-- Example 16. -/
def ex16 : Dataset := ⟨[], [(exN "g1", gr [(ex "steveChen", rdfType, ex "GoogleEmployee")])]⟩
/-- Example 17. -/
def ex17 : Dataset := ⟨[], [(exN "g2", gr [(ex "chadHurley", rdfType, ex "GoogleEmployee")])]⟩

/-- 3.4.2: Example 15 "RDFS-dataset-entails" Example 16. -/
theorem ex15_ex16 : (ctxSem rdfsIntRegime).Entails ex15 ex16 := by
  intro J ⟨A, _, hn⟩
  obtain ⟨x, H, h1, h2, h3⟩ := hn _ (List.mem_cons_self ..)
  refine ⟨A, graphTrueA_nil _ _, fun p hp => ?_⟩
  rw [List.mem_singleton.1 hp]
  exact ⟨x, H, h1, h2, rdfsIntRegime.entails_trans h3 (rdfsInt_sc' _ _ _)⟩

/-- A context model: names denote themselves; `graphOf` gives each listed name its graph. -/
def ctxModel (E : Regime) (F : List (String × String × String)) (hE : E.isInterp (factI F))
    (names : List (String × Graph)) : CtxInterp E where
  I := factI F
  isE := hE
  graphOf
    | .iri s => (names.find? (fun x => x.1 == s)).map Prod.snd
    | _ => none

def ex15Model : CtxInterp rdfsIntRegime :=
  ctxModel rdfsIntRegime [] (factI_rdfsInt [] (by decide))
    [(ex "g1", g15a), (ex "g2", g15b)]

/-- `ex:chadHurley a ex:YoutubeEmployee` does not RDFS-entail `ex:chadHurley a
    ex:GoogleEmployee` (no subclass statement). -/
theorem g15b_not_google :
    ¬ rdfsIntRegime.Entails g15b (gr [(ex "chadHurley", rdfType, ex "GoogleEmployee")]) := by
  intro h
  have := h (factI [(ex "chadHurley", rdfType, ex "YoutubeEmployee")])
    (factI_rdfsInt _ (by decide)) ((factI_gr _ _).2 (by decide))
  exact absurd ((factI_gr _ _).1 this) (by decide)

/-- 3.4.2: Example 15 "does not RDFS-dataset-entail" Example 17. -/
theorem ex15_not_ex17 : ¬ (ctxSem rdfsIntRegime).Entails ex15 ex17 := by
  intro h
  have hsat : (ctxSem rdfsIntRegime).sat ex15Model ex15 := by
    refine ⟨⟨fun _ => .iri "", fun _ => trivial⟩, graphTrueA_nil _ _, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨.iri (ex "g1"), g15a, rfl, by decide, rdfsIntRegime.entails_refl _⟩
    · rw [List.mem_singleton.1 hp]
      exact ⟨.iri (ex "g2"), g15b, rfl, by decide, rdfsIntRegime.entails_refl _⟩
  obtain ⟨A, _, hn⟩ := h _ hsat
  obtain ⟨x, H, h1, h2, h3⟩ := hn _ (List.mem_cons_self ..)
  cases h1
  have : H = g15b := by
    have h2' : (some g15b : Option Graph) = some H := by rw [← h2]; decide
    exact (Option.some.inj h2').symm
  subst this
  exact g15b_not_google h3

/-- Example 18. -/
def ex18 : Dataset :=
  ⟨[⟨exN "g1", exN "validAfter", .lit ⟨"2006", xsdGYear, none⟩⟩,
    ⟨exN "g1", exN "published", .lit ⟨"2013-08-26", xsdDate, none⟩⟩,
    ⟨exN "g2", exN "validAt", .lit ⟨"2005", xsdGYear, none⟩⟩],
   [(exN "g1", g15a), (exN "g2", g15b)]⟩

/-- 3.4.2: "Graph names used in triples that express metadata do not necessarily generate
    inconsistency" (Example 18 is dataset-consistent, simple entailment). -/
theorem ex18_consistent : (ctxSem simpleRegime).Consistent ex18 := by
  refine ⟨⟨allTrueI, trivial, fun _ => some (g15a ++ g15b)⟩, ⟨fun _ => (), fun _ => trivial⟩,
    allTrueI_graph _ _, fun p hp => ⟨(), g15a ++ g15b, den_allTrueI _ _, rfl, ?_⟩⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact entails_of_subgraph _ (fun t ht => List.mem_append.2 (Or.inl ht))
  · rw [List.mem_singleton.1 hp]
    exact entails_of_subgraph _ (fun t ht => List.mem_append.2 (Or.inr ht))

/-! ## 3.5 Dependence on the Web -/

def webDoc : String := ex "doc"
def webD : Dataset := ⟨[], [(.iri webDoc, gr [(ex "s", ex "p", ex "o")])]⟩
def webOnline : String → Graph := fun u => if u = webDoc then gr [(ex "s", ex "p", ex "o")] else []

/-- 3.5.3: "a single RDF dataset can lead to different entailments, depending on the state of
    the Web" (relation "equals", simple entailment): offline the dataset entails
    `{ex:x ex:y ex:z}`, online it does not. -/
theorem web_dependence :
    (derefSem simpleRegime offline .equals).Entails webD (.ofGraph (gr [(ex "x", ex "y", ex "z")])) ∧
    ¬ (derefSem simpleRegime webOnline .equals).Entails webD
        (.ofGraph (gr [(ex "x", ex "y", ex "z")])) := by
  constructor
  · intro I ⟨_, hn⟩
    have := hn _ (List.mem_cons_self ..)
    simp only [dOf, offline] at this
    exact absurd ((this _).2 (List.mem_cons_self ..)) (fun h => nomatch h)
  · intro h
    have hs : (derefSem simpleRegime webOnline .equals).sat ⟨factI [], trivial⟩ webD := by
      refine ⟨graphTrue_nil _, fun p hp => ?_⟩
      rw [List.mem_singleton.1 hp]
      show sameSet (webOnline webDoc) _
      rw [show webOnline webDoc = gr [(ex "s", ex "p", ex "o")] from by simp [webOnline]]
      exact fun _ => Iff.rfl
    have := (h _ hs).1
    exact absurd ((factI_gr _ _).1 this) (by decide)

/-! ## 3.6 Examples 19-20 (quad semantics) -/

/-- Example 19, as a dataset whose named graph `ex:x` holds the two triples. -/
def ex19 : Dataset := ⟨[], [(exN "x", gr [(ex "a", rdfType, ex "c"), (ex "c", rdfsSubClassOf, ex "d")])]⟩
/-- Example 20. -/
def ex20 : Dataset := ⟨[], [(exN "x", gr [(ex "a", rdfType, ex "d")])]⟩

/-- A quad-interpretation whose ternary extensions are a list of IRI quads `(s,p,o,g)`. -/
def quadFacts (QF : List (String × String × String × String)) : QuadInterp where
  U := String
  IR := fun _ => True
  IP := fun _ => True
  IEXT2 := fun _ _ _ => False
  IEXT3 := fun p x y z => (x, p, y, z) ∈ QF
  IS := id
  IL := fun _ => none
  LV := fun _ => False
  ne := ⟨"", trivial⟩
  il_ir := fun _ _ h => nomatch h
  iext2_ir := fun _ _ _ h => h.elim
  iext3_ir := fun _ _ _ _ _ => ⟨trivial, trivial, trivial⟩

/-- 3.6.1 leaves open whether Example 19 RDFS-dataset-entails Example 20 ("it is not clear
    how it can be extended to arbitrary entailment regimes"); under the simple quad semantics
    it does not. -/
theorem ex19_not_ex20_simple : ¬ quadSem.Entails ex19 ex20 := by
  intro h
  let Q := quadFacts [(ex "a", rdfType, ex "c", ex "x"), (ex "c", rdfsSubClassOf, ex "d", ex "x")]
  have hs : quadSem.sat Q ex19 := by
    refine ⟨fun _ => "", fun _ => trivial, graphTrueA_nil _ _, fun q hq => ?_⟩
    simp only [ex19, Dataset.quads, gr, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, trivial, List.mem_cons_self ..⟩
    · exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, trivial,
        List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)⟩
  obtain ⟨_, _, _, hq⟩ := h Q hs
  obtain ⟨s, p, o, g, h1, h2, h3, h4, _, h5⟩ := hq _ (List.mem_cons_self ..)
  cases h1; cases h2; cases h3; cases h4
  have h6 : (ex "a", rdfType, ex "d", ex "x") ∈
    [(ex "a", rdfType, ex "c", ex "x"), (ex "c", rdfsSubClassOf, ex "d", ex "x")] := h5
  exact absurd h6 (by decide)

/-! ## 3.7 Example 21 (quoted graphs) -/

/-- Example 21 (the undeclared prefix `rdfex:` is read as `rdf:`; see Observations). -/
def ex21 : Dataset :=
  ⟨[⟨exN "g", exN "quotes", .lit ⟨"ex:a  ex:b  []", ex "turtle", none⟩⟩],
   [(exN "g", [⟨exN "b", .iri rdfType, .iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#Property"⟩,
     ⟨exN "a", exN "b", .bnode 0⟩])]⟩

/-- 3.7: with a Turtle parser that reads the lexical form, the literal quotes the graph
    `{ex:a ex:b []}`. -/
theorem ex21_quotes (parse : String → Option Graph)
    (hp : parse "ex:a  ex:b  []" = some [⟨exN "a", exN "b", .bnode 0⟩]) :
    quotedGraph (ex "turtle") parse ⟨"ex:a  ex:b  []", ex "turtle", none⟩ =
      some [⟨exN "a", exN "b", .bnode 0⟩] := by
  simp [quotedGraph, hp]

/-! ## 3.8 Examples 22-24 (SPARQL ASK) -/

def g22a : Graph := gr [(ex "x", rdfType, ex "c"), (ex "c", rdfsSubClassOf, ex "d")]
def g22b : Graph := gr [(ex "y", rdfType, ex "c")]

/-- Example 22. -/
def ex22 : Dataset := ⟨[], [(exN "g1", g22a), (exN "g2", g22b)]⟩
/-- Example 23. -/
def q23 : AskQuery := [(some (exN "g1"), gr [(ex "x", rdfType, ex "d")])]
/-- Example 24. -/
def q24 : AskQuery :=
  [(some (exN "g1"), gr [(ex "x", rdfType, ex "d")]), (some (exN "g2"), gr [(ex "y", rdfType, ex "d")])]

theorem g22b_not_d : ¬ rdfsIntRegime.Entails g22b (gr [(ex "y", rdfType, ex "d")]) := by
  intro h
  have := h (factI [(ex "y", rdfType, ex "c")]) (factI_rdfsInt _ (by decide))
    ((factI_gr _ _).2 (by decide))
  exact absurd ((factI_gr _ _).1 this) (by decide)

/-- 3.8: Example 23 "with RDFS entailment regime would answer true". -/
theorem ask23 : askAnswer rdfsIntRegime ex22 q23 := by
  intro pat hp
  rw [List.mem_singleton.1 hp]
  exact ⟨g22a, List.mem_cons_self .., rdfsInt_sc _ _ _⟩

/-- 3.8: Example 24 "would answer false". -/
theorem ask24 : ¬ askAnswer rdfsIntRegime ex22 q24 := by
  intro h
  obtain ⟨G, hG, hE⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have : G = g22b := by
    simp only [ex22, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hG
    rcases hG with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (by decide)
    · exact h2
  subst this
  exact g22b_not_d hE

theorem q23_dataset : q23.toDataset = ⟨[], [(exN "g1", gr [(ex "x", rdfType, ex "d")])]⟩ := by
  decide

theorem q24_dataset : q24.toDataset =
    ⟨[], [(exN "g1", gr [(ex "x", rdfType, ex "d")]), (exN "g2", gr [(ex "y", rdfType, ex "d")])]⟩ := by
  decide

/-- 3.8, context semantics on Example 22-23: dataset-entailment agrees with the ASK answer
    (true). -/
theorem ctx_ex22_q23 : (ctxSem rdfsIntRegime).Entails ex22 q23.toDataset := by
  rw [q23_dataset]
  intro J ⟨A, _, hn⟩
  obtain ⟨x, H, h1, h2, h3⟩ := hn _ (List.mem_cons_self ..)
  refine ⟨A, graphTrueA_nil _ _, fun p hp => ?_⟩
  rw [List.mem_singleton.1 hp]
  exact ⟨x, H, h1, h2, rdfsIntRegime.entails_trans h3 (rdfsInt_sc _ _ _)⟩

def ex22CtxModel : CtxInterp rdfsIntRegime :=
  ctxModel rdfsIntRegime [] (factI_rdfsInt [] (by decide)) [(ex "g1", g22a), (ex "g2", g22b)]

/-- 3.8, context semantics on Example 22-24: no dataset-entailment, as the ASK answer
    (false). -/
theorem ctx_ex22_not_q24 : ¬ (ctxSem rdfsIntRegime).Entails ex22 q24.toDataset := by
  rw [q24_dataset]
  intro h
  have hsat : (ctxSem rdfsIntRegime).sat ex22CtxModel ex22 := by
    refine ⟨⟨fun _ => .iri "", fun _ => trivial⟩, graphTrueA_nil _ _, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨.iri (ex "g1"), g22a, rfl, by decide, rdfsIntRegime.entails_refl _⟩
    · rw [List.mem_singleton.1 hp]
      exact ⟨.iri (ex "g2"), g22b, rfl, by decide, rdfsIntRegime.entails_refl _⟩
  obtain ⟨A, _, hn⟩ := h _ hsat
  obtain ⟨x, H, h1, h2, h3⟩ := hn _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  cases h1
  have : H = g22b := by
    have h2' : (some g22b : Option Graph) = some H := by rw [← h2]; decide
    exact (Option.some.inj h2').symm
  subst this
  exact g22b_not_d h3

def ex22PairModel : PairInterp rdfsIntRegime :=
  pairModel rdfsIntRegime [] [(ex "g1", g22a), (ex "g2", g22b)]
    (pairNames_rdfsInt [] _ (by decide) (by decide))

/-- 3.8: under the 3.3 semantics Example 22 does NOT dataset-entail the dataset of
    Example 23, although the ASK query answers true. -/
theorem pair_ex22_not_q23 : ¬ (pairSem rdfsIntRegime).Entails ex22 q23.toDataset := by
  rw [q23_dataset]
  intro h
  have hsat : (pairSem rdfsIntRegime).sat ex22PairModel ex22 := by
    refine ⟨⟨fun _ => .iri "", fun _ => trivial⟩, graphTrueA_nil _ _, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · rw [List.mem_singleton.1 hp]; rfl
  obtain ⟨A, _, hn⟩ := h _ hsat
  have h1 := hn _ (List.mem_cons_self ..)
  have h1' : den ex22PairModel.I A.1 (exN "g1") = some (quoteMU (exN "g1", g22a)) := rfl
  rw [h1'] at h1
  have h2 := (ex22PairModel.quote_inj _ _ (Option.some.inj h1)).2
  exact absurd ((h2 ⟨exN "c", .iri rdfsSubClassOf, exN "d"⟩).1 (by decide)) (by decide)

theorem ex22_wf : ex22.WF := by
  refine ⟨fun p hp => ?_, by decide⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · trivial
  · rw [List.mem_singleton.1 hp]; trivial

theorem q23_wf : q23.toDataset.WF := by
  rw [q23_dataset]
  refine ⟨fun p hp => ?_, by decide⟩
  rw [List.mem_singleton.1 hp]; trivial

/-- 3.8: "a semantics where the graph name denotes the graph or named graph is not
    compatible in this sense" (for the pair semantics of 3.3, RDFS fragment). -/
theorem pair_not_ask_compatible : ¬ SparqlAskCompatible (pairSem rdfsIntRegime) rdfsIntRegime :=
  fun h => pair_ex22_not_q23 ((h ex22 q23 ex22_wf q23_wf).2 ask23)

end Owl2Verify.SemWeb.Full.RdfMisc
