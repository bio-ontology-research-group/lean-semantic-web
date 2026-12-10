import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Instances

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples

  Validation against the document's own examples, Sections 1–5.
  Positive claims ("X is an answer under regime R") are proved for EVERY
  entailment relation with the properties the document assumes (the parameter
  structures of `Regimes.lean`).  Negative claims ("X is the only answer") are
  proved for the concrete simple-entailment instance `simpleRelation` only,
  since the abstract parameters do not determine non-entailment.
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull

/-! ## Helpers -/

/-- The empty Skolem function (for scoping graphs without blank nodes). -/
def noSk : SkolemMap := fun _ => none

theorem Term.sk_none (t : Term) : t.sk noSk = t := by cases t <;> rfl
theorem Graph.sk_none (G : Graph) : G.sk noSk = G := by
  induction G with
  | nil => rfl
  | cons t G ih =>
    simp only [Graph.sk, List.map_cons, Triple.sk, Term.sk_none] at *
    rw [ih]

theorem isSkolemization_none (SG : Graph) (B : BGP) (h : SG.bnodes = []) :
    IsSkolemization noSk SG B :=
  ⟨fun b => by simp [noSk, h], fun _ _ _ h _ => by simp [noSk] at h, fun _ _ h => by simp [noSk] at h⟩

/-- Solution mapping given by a finite list of bindings. -/
def mkSol (l : List (Var × Term)) : SolMap := fun v => l.lookup v

theorem lookup_isSome_iff (l : List (Var × Term)) (v : Var) :
    (l.lookup v).isSome ↔ v ∈ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup_cons, List.map_cons, List.mem_cons]
    by_cases h : v = a
    · subst h; simp
    · have : (v == a) = false := by simpa using h
      simp [this, ih, h]

theorem mem_of_lookup (l : List (Var × Term)) (v : Var) (t : Term) (h : l.lookup v = some t) :
    (v, t) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup_cons] at h
    by_cases hv : v = a
    · subst hv; simp at h; subst h; simp
    · have : (v == a) = false := by simpa using hv
      simp only [this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem domEq_mkSol (l : List (Var × Term)) (vs : List Var) (h : l.map Prod.fst = vs) :
    DomEq (mkSol l) vs := fun v => by rw [← h]; exact lookup_isSome_iff l v

theorem instDomEq_empty_nil : InstDomEq InstMap.empty [] := fun _ => by simp [InstMap.empty]

/-- Decidable check for (C2) of §2/§4 on a finite list of bindings. -/
def inVocabB (VMinus : List IRI) : Term → Bool
  | .iri i => VMinus.contains i
  | _ => false

def c2VocabCheck (VMinus : List IRI) (SG : Graph) (l : List (Var × Term)) : Bool :=
  l.all fun p => SG.terms.contains p.2 || inVocabB VMinus p.2

theorem c2Vocab_of_check (VMinus : List IRI) (SG : Graph) (B : BGP) (l : List (Var × Term))
    (h : c2VocabCheck VMinus SG l = true) : C2Vocab VMinus SG B (mkSol l) := by
  intro x _ t ht
  have hm := mem_of_lookup l x t ht
  have := List.all_eq_true.mp h _ hm
  simp only [Bool.or_eq_true] at this
  rcases this with h1 | h1
  · exact Or.inl (by simpa using h1)
  · right
    cases t with
    | iri i => exact ⟨i, rfl, by simpa [inVocabB] using h1⟩
    | lit _ => simp [inVocabB] at h1
    | bnode _ => simp [inVocabB] at h1

theorem c2Vocab_of_terms (VMinus : List IRI) (SG : Graph) (B : BGP) (l : List (Var × Term))
    (h : ∀ p ∈ l, p.2 ∈ SG.terms) : C2Vocab VMinus SG B (mkSol l) :=
  fun x _ t ht => Or.inl (h _ (mem_of_lookup l x t ht))

/-- A solution of an RDF-style regime for a BGP without blank nodes over a scoping
  graph without blank nodes, from its ingredients. -/
theorem solution_of_ground (E : EntailmentRelation) (c2 : C2Cond) (SG : Graph) (B : BGP)
    (l : List (Var × Term)) (G' : Graph)
    (hv : l.map Prod.fst = B.vars) (hb : B.bnodes = []) (hSG : SG.bnodes = [])
    (hinst : InstGraph (mkSol l) InstMap.empty B G') (hwf : G'.wellFormed = true)
    (hg : G'.ground = true) (hent : E.entails SG G') (hc2 : c2 SG B (mkSol l)) :
    RegimeSolution E c2 SG B (mkSol l) := by
  refine ⟨noSk, isSkolemization_none SG B hSG, InstMap.empty, domEq_mkSol l _ hv,
    ⟨by rw [hb]; exact instDomEq_empty_nil, G', hinst, hwf, hent⟩, ⟨G', hinst, ?_, ?_⟩, hc2⟩
  · rw [Graph.sk_none]; exact hg
  · rw [Graph.sk_none, Graph.sk_none]; exact hent

/-- Under simple entailment, (C1) for a ground instance means: the Skolemised
  instance triples are in the Skolemised scoping graph. -/
theorem simple_C1_mem {sk SG B μ σ} (h : C1 simpleRelation sk SG B μ σ) :
    ∃ G', InstGraph μ σ B G' ∧ ∀ t ∈ G'.sk sk, t ∈ SG.sk sk := by
  obtain ⟨G', hi, hg, he⟩ := h
  exact ⟨G', hi, (simpleEntails_ground_iff _ _ hg).mp he⟩

/-- Pattern builders. -/
def tpVar (v : Var) (p o : IRI) : TriplePattern := ⟨.var v, .term (.iri p), .term (.iri o)⟩
def iriT (s p o : IRI) : Triple := ⟨.iri s, .iri p, .iri o⟩

/-! ## §1.2 Effects of Different Entailment Regimes -/

/-- §1.2 data (1)–(5). -/
def g12 : Graph :=
  [ iriT (ex "book1") (rdf "type") (ex "Publication"),
    iriT (ex "book2") (rdf "type") (ex "Article"),
    iriT (ex "Article") (rdfs "subClassOf") (ex "Publication"),
    iriT (ex "publishes") (rdfs "range") (ex "Publication"),
    iriT (ex "MITPress") (ex "publishes") (ex "book3") ]

/-- `SELECT ?prop WHERE { ?prop rdf:type rdf:Property }` -/
def bgpProp : BGP := [tpVar "prop" (rdf "type") (rdf "Property")]
/-- `SELECT ?pub WHERE { ?pub rdf:type ex:Publication }` -/
def bgpPub : BGP := [tpVar "pub" (rdf "type") (ex "Publication")]

/-- §1.2 "Under RDF entailment, the RDF rule rdf1 can be used on (5) to derive the
  triple ex:publishes rdf:type rdf:Property which means that ex:publishes is a
  valid binding for ?prop" — for every RDF entailment relation. -/
theorem ex12_rdf_publishes (E : RDFEntailment) :
    (rdfRegime E).solution g12 bgpProp (mkSol [("prop", .iri (ex "publishes"))]) := by
  apply solution_of_ground _ _ _ _ _ [typeT (.iri (ex "publishes")) (rdf "Property")]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact E.rdf1 g12 (.iri (ex "MITPress")) (.iri (ex "book3")) (ex "publishes") (by decide)
  · exact c2Vocab_of_check _ _ _ _ (by decide)

/-- §1.2 "Clearly, ex:book1 is an answer due to triple (1)" (any regime of §§2,4). -/
theorem ex12_book1 (E : RDFEntailment) :
    (rdfRegime E).solution g12 bgpPub (mkSol [("pub", .iri (ex "book1"))]) := by
  apply solution_of_ground _ _ _ _ _ [iriT (ex "book1") (rdf "type") (ex "Publication")]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact E.subgraph _ _ (by decide)
  · exact c2Vocab_of_check _ _ _ _ (by decide)

/-- §1.2 RDFS: "the rule rdfs9 can be applied to the triples (3) and (2) to derive
  (6) ex:book2 rdf:type ex:Publication" — ex:book2 is an answer. -/
theorem ex12_rdfs_book2 (E : RDFSEntailment) :
    (rdfsRegime E).solution g12 bgpPub (mkSol [("pub", .iri (ex "book2"))]) := by
  apply solution_of_ground _ _ _ _ _ [iriT (ex "book2") (rdf "type") (ex "Publication")]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact E.rdfs9 g12 (.iri (ex "Article")) (.iri (ex "book2")) (.iri (ex "Publication"))
      (by decide) (by decide)
  · exact c2Vocab_of_check _ _ _ _ (by decide)

/-- §1.2 RDFS: "The rule rdfs3 can be applied to (4) and (5) to derive (7)
  ex:book3 rdf:type ex:Publication" — ex:book3 is an answer. -/
theorem ex12_rdfs_book3 (E : RDFSEntailment) :
    (rdfsRegime E).solution g12 bgpPub (mkSol [("pub", .iri (ex "book3"))]) := by
  apply solution_of_ground _ _ _ _ _ [iriT (ex "book3") (rdf "type") (ex "Publication")]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact E.rdfs3 g12 (ex "publishes") (.iri (ex "Publication")) (.iri (ex "MITPress"))
      (.iri (ex "book3")) (by decide) (by decide)
  · exact c2Vocab_of_check _ _ _ _ (by decide)

/-- Instantiating a one-pattern BGP `?v p o` with a solution binding `v` to `t`. -/
theorem instGraph_tpVar (μ : SolMap) (σ : InstMap) (v : Var) (p o : IRI) (t : Term) (G' : Graph)
    (hμ : μ v = some t) (h : InstGraph μ σ [tpVar v p o] G') : G' = [⟨t, .iri p, .iri o⟩] := by
  simp [InstGraph, applyP, applyTP, applyPT, tpVar, hμ, BGP.toGraph?, TriplePattern.toTriple?,
    PTerm.toTerm?, List.mapM, List.mapM.loop] at h
  exact h.symm

/-- §1.2 "Under simple ... entailment, ex:book1 is the only answer": every
  solution of the simple-entailment version of the regime binds ?pub to ex:book1
  (any (C2), any Skolemization). -/
theorem ex12_simple_only_book1 (c2 : C2Cond) (μ : SolMap)
    (h : RegimeSolution simpleRelation c2 g12 bgpPub μ) : μ "pub" = some (.iri (ex "book1")) := by
  obtain ⟨sk, hskol, σ, hd, _, hc1, _⟩ := h
  have hsome : (μ "pub").isSome := (hd "pub").mpr (by decide)
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨G', hi, hm⟩ := simple_C1_mem hc1
  have hG := instGraph_tpVar μ σ "pub" _ _ t G' ht hi
  subst hG
  have hmem := hm _ (List.mem_singleton_self _)
  have hsk : g12.sk sk = g12 := by
    simp [g12, Graph.sk, Triple.sk, Term.sk, iriT]
  rw [hsk] at hmem
  simp only [Triple.sk] at hmem
  have key : ∀ tr ∈ g12, tr.p = .iri (rdf "type") → tr.o = .iri (ex "Publication") →
      tr.s = .iri (ex "book1") := by decide
  have := key _ hmem rfl rfl
  rw [ht]
  cases t with
  | iri i => simp [Term.sk] at this; rw [this]
  | lit l => simp [Term.sk] at this
  | bnode b =>
    have hb : g12.bnodes = [] := by decide
    have hn : sk b = none := by
      cases hs : sk b with
      | none => rfl
      | some _ =>
        have := (hskol.1 b).mp (by simp [hs])
        rw [hb] at this; cases this
    simp [Term.sk, hn] at this

/-- §1.2 "Under simple entailment the query has an empty answer" for
  `?prop rdf:type rdf:Property`. -/
theorem ex12_simple_prop_empty (c2 : C2Cond) (μ : SolMap) :
    ¬ RegimeSolution simpleRelation c2 g12 bgpProp μ := by
  intro ⟨sk, hskol, σ, hd, _, hc1, _⟩
  have hsome : (μ "prop").isSome := (hd "prop").mpr (by decide)
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨G', hi, hm⟩ := simple_C1_mem hc1
  have hG := instGraph_tpVar μ σ "prop" _ _ t G' ht hi
  subst hG
  have hmem := hm _ (List.mem_singleton_self _)
  have hsk : g12.sk sk = g12 := by
    simp [g12, Graph.sk, Triple.sk, Term.sk, iriT]
  rw [hsk] at hmem
  have key : ∀ tr ∈ g12, tr.o ≠ .iri (rdf "Property") := by decide
  exact key _ hmem (by simp [Triple.sk, Term.sk])


/-! ## General lemmas used below (and in Appendix C) -/

theorem mem_toGraph {B : BGP} {G : Graph} (h : B.toGraph? = some G) {tp : TriplePattern} (htp : tp ∈ B) :
    ∃ tr ∈ G, tp.toTriple? = some tr := by
  induction B generalizing G with
  | nil => cases htp
  | cons a B ih =>
    simp only [BGP.toGraph?, List.mapM_cons] at h
    cases ha : a.toTriple? with
    | none => simp [ha] at h
    | some tra =>
      cases hb : B.mapM TriplePattern.toTriple? with
      | none => simp [ha, hb] at h
      | some Gb =>
        simp [ha, hb] at h
        subst h
        rcases List.mem_cons.mp htp with h1 | h1
        · subst h1; exact ⟨tra, List.mem_cons_self .., ha⟩
        · obtain ⟨tr, htr, h2⟩ := ih hb h1
          exact ⟨tr, List.mem_cons_of_mem _ htr, h2⟩

/-- Generic builder for RDF-style solutions with an explicit Skolemization. -/
theorem solution_of (E : EntailmentRelation) (c2 : C2Cond) (SG : Graph) (B : BGP)
    (l : List (Var × Term)) (G' : Graph) (sk : SkolemMap) (hsk : IsSkolemization sk SG B)
    (hv : l.map Prod.fst = B.vars) (hb : B.bnodes = [])
    (hinst : InstGraph (mkSol l) InstMap.empty B G') (hwf : G'.wellFormed = true)
    (hent : E.entails SG G') (hg : (G'.sk sk).ground = true) (hent' : E.entails (SG.sk sk) (G'.sk sk))
    (hc2 : c2 SG B (mkSol l)) : RegimeSolution E c2 SG B (mkSol l) :=
  ⟨sk, hsk, InstMap.empty, domEq_mkSol l _ hv,
    ⟨by rw [hb]; exact instDomEq_empty_nil, G', hinst, hwf, hent⟩, ⟨G', hinst, hg, hent'⟩, hc2⟩

/-- Skolem function from a finite table. -/
def skolOf (l : List (BNode × IRI)) : SkolemMap := fun b => l.lookup b

theorem mem_of_lookup' {α : Type} (l : List (String × α)) (v : String) (t : α) (h : l.lookup v = some t) :
    (v, t) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup_cons] at h
    by_cases hv : v = a
    · subst hv; simp at h; subst h; simp
    · have : (v == a) = false := by simpa using hv
      simp only [this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_isSome_iff' {α : Type} (l : List (String × α)) (v : String) :
    (l.lookup v).isSome ↔ v ∈ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup_cons, List.map_cons, List.mem_cons]
    by_cases h : v = a
    · subst h; simp
    · have : (v == a) = false := by simpa using h
      simp [this, ih, h]

/-- A Skolem table is a Skolemization if its keys are the blank nodes of SG, its
  values are pairwise distinct and fresh (all checked by `decide`). -/
theorem isSkolemization_skolOf (l : List (BNode × IRI)) (SG : Graph) (B : BGP)
    (hk : ∀ b, b ∈ l.map Prod.fst ↔ b ∈ SG.bnodes)
    (hinj : ∀ p ∈ l, ∀ q ∈ l, p.2 = q.2 → p.1 = q.1)
    (hfresh : ∀ p ∈ l, Term.iri p.2 ∉ SG.vocab ∧ Term.iri p.2 ∉ B.vocab) :
    IsSkolemization (skolOf l) SG B :=
  ⟨fun b => by rw [skolOf, lookup_isSome_iff']; exact hk b,
   fun b c i h1 h2 => hinj _ (mem_of_lookup' l b i h1) _ (mem_of_lookup' l c i h2) rfl,
   fun b i h => hfresh _ (mem_of_lookup' l b i h)⟩

/-! ## §3.1 Blank Nodes in the Queried Graph -/

/-- §3.1 "let skol be a prefix that denotes a fresh IRI not occurring in G". -/
def skolNS : String := "http://example.org/.well-known/genid/"

/-- §3.1 G: `ex:a ex:b _:c . _:d ex:e ex:f .` -/
def g31 : Graph := [⟨.iri (ex "a"), .iri (ex "b"), .bnode "c"⟩, ⟨.bnode "d", .iri (ex "e"), .iri (ex "f")⟩]
/-- §3.1 G1: `ex:a ex:b _:b1 . _:b2 ex:e ex:f .` -/
def g31_1 : Graph := [⟨.iri (ex "a"), .iri (ex "b"), .bnode "b1"⟩, ⟨.bnode "b2", .iri (ex "e"), .iri (ex "f")⟩]
/-- §3.1 G3: `ex:a ex:b _:b1 . _:b1 ex:e ex:f .` -/
def g31_3 : Graph := [⟨.iri (ex "a"), .iri (ex "b"), .bnode "b1"⟩, ⟨.bnode "b1", .iri (ex "e"), .iri (ex "f")⟩]
/-- §3.1 BGP `ex:a ex:b ?x . ?y ex:e ex:f .` -/
def bgp31 : BGP := [⟨.term (.iri (ex "a")), .term (.iri (ex "b")), .var "x"⟩,
  ⟨.var "y", .term (.iri (ex "e")), .term (.iri (ex "f"))⟩]
/-- §3.1 "The Skolem function maps _:c to skol:c and _:d to skol:d." -/
def sk31Table : List (BNode × IRI) := [("c", skolNS ++ "c"), ("d", skolNS ++ "d")]

theorem sk31_isSkolemization : IsSkolemization (skolOf sk31Table) g31 bgp31 :=
  isSkolemization_skolOf _ _ _ (fun b => by
    have : g31.bnodes = ["c", "d"] := by decide
    rw [this]; simp [sk31Table]) (by decide) (by decide)

/-- §3.1 "The graph G simply entails G1 ... but not G3". -/
theorem ex31_entails_G1 : simpleEntails g31 g31_1 :=
  ⟨fun b => if b = "b1" then .bnode "c" else if b = "b2" then .bnode "d" else .bnode b, by decide⟩
theorem ex31_not_entails_G3 : ¬ simpleEntails g31 g31_3 := by
  intro ⟨σ, h⟩
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [g31, Triple.inst, Term.inst, List.mem_cons, List.mem_nil_iff, or_false,
    Triple.mk.injEq] at h1 h2
  rcases h1 with ⟨-, -, h1⟩ | ⟨h1, -, -⟩ <;> rcases h2 with ⟨h2, -, -⟩ | ⟨h2, -, -⟩ <;>
    simp_all

/-- §3.1: μ with x ↦ _:c, y ↦ _:d is a solution (for any entailment relation
  and any (C2) of the form "occurs in SG or in V-Minus"). -/
theorem ex31_solution (E : EntailmentRelation) (V : List IRI) :
    RegimeSolution E (C2Vocab V) g31 bgp31 (mkSol [("x", .bnode "c"), ("y", .bnode "d")]) :=
  solution_of E _ _ _ _ g31 _ sk31_isSkolemization (by decide) (by decide) (by decide) (by decide)
    (E.subgraph _ _ (fun _ h => h)) (by decide) (E.subgraph _ _ (fun _ h => h))
    (c2Vocab_of_terms _ _ _ _ (by decide))

/-- §3.1 the possible solution μ1 (x ↦ _:b1, y ↦ _:b2) is a possible solution
  under simple entailment ... -/
theorem ex31_mu1_possible :
    PossibleSolution simpleRelation g31 bgp31 (mkSol [("x", .bnode "b1"), ("y", .bnode "b2")]) :=
  ⟨domEq_mkSol _ _ (by decide), InstMap.empty, by
    rw [show bgp31.bnodes = [] by decide]; exact instDomEq_empty_nil,
    g31_1, by decide, by decide, ex31_entails_G1⟩

/-- ... but not a solution: (C1) fails since sk is not defined for _:b1. -/
theorem ex31_mu1_not_solution (c2 : C2Cond) :
    ¬ Solution simpleRelation c2 (skolOf sk31Table) g31 bgp31
      (mkSol [("x", .bnode "b1"), ("y", .bnode "b2")]) := by
  intro ⟨σ, _, _, ⟨G', hi, hg, _⟩, _⟩
  have hi' : G' = g31_1 := by
    have : (applyP (mkSol [("x", .bnode "b1"), ("y", .bnode "b2")]) σ bgp31).toGraph? = some g31_1 := by
      rfl
    rw [hi] at this; exact Option.some.inj this
  subst hi'
  revert hg; decide

/-- §3.1 "importantly there is just one solution under condition (C1)": under
  simple entailment, for every Skolemization, every (C2) of the vocabulary form,
  every solution binds x to _:c and y to _:d. -/
theorem ex31_unique (V : List IRI) (sk : SkolemMap) (μ : SolMap)
    (hsk : IsSkolemization sk g31 bgp31) (h : Solution simpleRelation (C2Vocab V) sk g31 bgp31 μ) :
    μ "x" = some (.bnode "c") ∧ μ "y" = some (.bnode "d") := by
  obtain ⟨σ, hd, ⟨_, G0, hi0, _, he0⟩, hc1, _⟩ := h
  obtain ⟨tx, hx⟩ := Option.isSome_iff_exists.mp ((hd "x").mpr (by decide))
  obtain ⟨ty, hy⟩ := Option.isSome_iff_exists.mp ((hd "y").mpr (by decide))
  have hP : ∀ G', InstGraph μ σ bgp31 G' →
      G' = [⟨.iri (ex "a"), .iri (ex "b"), tx⟩, ⟨ty, .iri (ex "e"), .iri (ex "f")⟩] := by
    intro G' hG
    simp [InstGraph, applyP, applyTP, applyPT, bgp31, hx, hy, BGP.toGraph?,
      TriplePattern.toTriple?, PTerm.toTerm?, List.mapM, List.mapM.loop] at hG
    exact hG.symm
  have hb : g31.bnodes = ["c", "d"] := by decide
  obtain ⟨kc, hkc⟩ := Option.isSome_iff_exists.mp ((hsk.1 "c").mpr (by rw [hb]; simp))
  obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp ((hsk.1 "d").mpr (by rw [hb]; simp))
  have hfc := (hsk.2.2 "c" kc hkc).1
  have hfd := (hsk.2.2 "d" kd hkd).1
  -- (C1): the Skolemised instance is ground and in sk(G)
  obtain ⟨G', hi, hg, he⟩ := hc1
  have hG' := hP G' hi
  subst hG'
  have hm := (simpleEntails_ground_iff _ _ hg).mp he
  have hm1 := hm _ (List.mem_cons_self ..)
  have hm2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [g31, Graph.sk, List.map_cons, List.map_nil, Triple.sk, Term.sk, hkc, hkd,
    List.mem_cons, List.mem_nil_iff, or_false, Triple.mk.injEq] at hm1 hm2
  -- the possible-solution witness: simple entailment of the (unSkolemised) instance
  have hG0 := hP G0 hi0
  subst hG0
  obtain ⟨σ', he'⟩ := he0
  have he1 := he' _ (List.mem_cons_self ..)
  have he2 := he' _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [g31, Triple.inst, Term.inst, List.mem_cons, List.mem_nil_iff, or_false,
    Triple.mk.injEq] at he1 he2
  have hvoc : ∀ k, Term.iri k ∉ g31.vocab → k ≠ ex "a" ∧ k ≠ ex "b" ∧ k ≠ ex "e" ∧ k ≠ ex "f" := by
    intro k hk
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro hk'; subst hk'; exact hk (by decide))
  have hcd := hvoc kc hfc
  have hdd := hvoc kd hfd
  constructor
  · rw [hx]
    rcases hm1 with ⟨-, -, h3⟩ | ⟨h3, -, -⟩
    · cases tx with
      | iri i =>
        simp at h3; subst h3
        rcases he1 with ⟨-, -, h4⟩ | ⟨h4, -, -⟩ <;> simp at h4
      | lit l => simp at h3
      | bnode z =>
        cases hz : sk z with
        | none => simp [hz] at h3
        | some k =>
          simp [hz] at h3; subst h3
          have := hsk.2.1 z "c" k hz hkc
          subst this; rfl
    · simp at h3; exact absurd h3.symm hdd.1
  · rw [hy]
    rcases hm2 with ⟨-, h3, -⟩ | ⟨h3, -, -⟩
    · exact absurd h3 (by decide)
    · cases ty with
      | iri i =>
        simp at h3; subst h3
        rcases he2 with ⟨-, h4, -⟩ | ⟨h4, -, -⟩
        · exact absurd h4 (by decide)
        · simp at h4
      | lit l => simp at h3
      | bnode z =>
        cases hz : sk z with
        | none => simp [hz] at h3
        | some k =>
          simp [hz] at h3; subst h3
          have := hsk.2.1 z "d" k hz hkd
          subst this; rfl


/-! ## §3.2 Answers from Axiomatic Triples -/

/-- §3.2 scoping graph: `ex:a ex:b ex:c . ex:d rdf:type rdf:Bag . ex:d rdf:_1 ex:a .` -/
def g32 : Graph :=
  [ iriT (ex "a") (ex "b") (ex "c"), iriT (ex "d") (rdf "type") (rdf "Bag"),
    iriT (ex "d") (rdfMember 1) (ex "a") ]
/-- `SELECT ?x WHERE { ?x rdf:type rdf:Property }` -/
def bgpX : BGP := [tpVar "x" (rdf "type") (rdf "Property")]

theorem rdfMember_one : rdfMember 1 = rdf "_1" := by decide

/-- §3.2 μ1: "ex:a ex:b ex:c RDF entails ex:b a rdf:Property (see also the RDF
  entailment rule rdf1)". -/
theorem ex32_mu1 (E : RDFEntailment) : (rdfRegime E).solution g32 bgpX (mkSol [("x", .iri (ex "b"))]) := by
  apply solution_of_ground _ _ _ _ _ [typeT (.iri (ex "b")) (rdf "Property")]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact E.rdf1 g32 (.iri (ex "a")) (.iri (ex "c")) (ex "b") (by decide)
  · exact c2Vocab_of_check _ _ _ _ (by decide)

/-- An axiomatic `X rdf:type rdf:Property` answer satisfying (C2) is a solution
  over any scoping graph without blank nodes. -/
theorem axiomatic_solution (E : RDFEntailment) (SG : Graph) (X : IRI) (hSG : SG.bnodes = [])
    (hax : IsRdfAxiomatic (typeT (.iri X) (rdf "Property")))
    (hc2 : C2Vocab rdfVMinus SG bgpX (mkSol [("x", .iri X)])) :
    (rdfRegime E).solution SG bgpX (mkSol [("x", .iri X)]) := by
  apply solution_of_ground _ _ _ _ _ [typeT (.iri X) (rdf "Property")]
    rfl (by decide) hSG rfl rfl rfl
  · exact E.axiomatic SG _ hax
  · exact hc2

/-- §3.2 μ2 (rdf:type, occurs in SG and in rdfV-Minus), μ3 (rdf:subject, in
  rdfV-Minus only), μ4 (rdf:_1, occurs in SG) are solutions. -/
theorem ex32_mu2_mu3_mu4 (E : RDFEntailment) :
    (rdfRegime E).solution g32 bgpX (mkSol [("x", .iri (rdf "type"))]) ∧
    (rdfRegime E).solution g32 bgpX (mkSol [("x", .iri (rdf "subject"))]) ∧
    (rdfRegime E).solution g32 bgpX (mkSol [("x", .iri (rdfMember 1))]) := by
  refine ⟨axiomatic_solution E _ _ (by decide) (Or.inl ⟨"type", by decide, rfl⟩)
      (c2Vocab_of_check _ _ _ _ (by decide)),
    axiomatic_solution E _ _ (by decide) (Or.inl ⟨"subject", by decide, rfl⟩)
      (c2Vocab_of_check _ _ _ _ (by decide)),
    axiomatic_solution E _ _ (by decide) (Or.inr (Or.inl ⟨1, by decide, rfl⟩))
      (c2Vocab_of_check _ _ _ _ (by decide))⟩

/-- §3.2 μ5: "since μ5(x)=rdf:_2 occurs neither in SG nor in rdfV-Minus, this
  solution mapping is not a solution" — for every RDF entailment relation. -/
theorem ex32_mu5_not (E : RDFEntailment) :
    ¬ (rdfRegime E).solution g32 bgpX (mkSol [("x", .iri (rdfMember 2))]) := by
  intro ⟨_, _, _, _, _, _, hc2⟩
  rcases hc2 "x" (by decide) _ rfl with h | ⟨i, hi, hm⟩
  · revert h; decide
  · simp at hi; subst hi; revert hm; decide

/-! ## §3.3 Literals in the Subject Position -/

/-- §3.3 "solution mappings that map variables that occur in the subject
  position of the basic graph pattern BGP to literals will not be returned as
  solutions" — for every RDF-style regime. -/
theorem no_literal_subject (E : EntailmentRelation) (c2 : C2Cond) (sk : SkolemMap) (SG : Graph)
    (B : BGP) (μ : SolMap) (x : Var) (tp : TriplePattern) (htp : tp ∈ B) (hs : tp.s = .var x)
    (h : Solution E c2 sk SG B μ) : ∀ l, μ x ≠ some (.lit l) := by
  intro l hl
  obtain ⟨σ, _, ⟨_, G', hi, hwf, _⟩, _, _⟩ := h
  have hmem : applyTP μ σ tp ∈ applyP μ σ B := List.mem_map_of_mem htp
  obtain ⟨tr, htr, htt⟩ := mem_toGraph hi hmem
  have hwt := List.all_eq_true.mp hwf tr htr
  simp [applyTP, hs, applyPT, hl, TriplePattern.toTriple?, PTerm.toTerm?] at htt
  revert htt
  split
  · rename_i s p o h1 h2 h3
    intro h; cases h
    simp at h1; subst h1
    simp [Triple.wellFormed, Term.isLit] at hwt
  · intro h; cases h

/-! ## §3.4 Boolean Queries -/

/-- §3.4 "if the queried graph is the empty graph, the query pattern has four
  solution triples from rdfV-Minus": in fact every X among the seven RDF
  axiomatic property names (all in rdfV-Minus) gives a solution, so there are
  at least seven (see Observations). -/
theorem ex34_seven_solutions (E : RDFEntailment) :
    (∀ X ∈ rdfAxiomaticPropertyNames,
      (rdfRegime E).solution [] bgpX (mkSol [("x", .iri (rdf X))])) ∧
    (rdfAxiomaticPropertyNames.map rdf).Nodup ∧ rdfAxiomaticPropertyNames.length = 7 := by
  refine ⟨fun X hX => axiomatic_solution E _ _ (by decide) (Or.inl ⟨X, hX, rfl⟩) ?_, by decide, rfl⟩
  apply c2Vocab_of_check
  simp only [c2VocabCheck, List.all_cons, List.all_nil, Bool.and_true, inVocabB]
  have : rdf X ∈ rdfVMinus := by
    simp only [rdfVMinus, List.mem_map]
    have hsub : ∀ y ∈ rdfAxiomaticPropertyNames, y ∈ rdfLocalNames := by decide
    exact ⟨X, hsub X hX, rfl⟩
  simp [this]

/-- §3.4 `ASK { rdf:type rdf:type rdf:Property }` against the empty graph is yes. -/
theorem ex34_ask_ground (E : RDFEntailment) :
    AskAnswer (rdfRegime E) [] [⟨.term (.iri (rdf "type")), .term (.iri (rdf "type")),
      .term (.iri (rdf "Property"))⟩] :=
  ⟨mkSol [], solution_of_ground _ _ _ _ [] [typeT (.iri (rdf "type")) (rdf "Property")]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (E.axiomatic _ _ (Or.inl ⟨"type", by decide, rfl⟩)) (fun x hx => by cases hx)⟩

/-- §3.4 "queries such as ASK { rdf:_n a rdf:Property } will always be answered
  with yes (true) even if rdf:_n does not occur in the scoping graph" (here: the
  empty graph, every n ≥ 1). -/
theorem ex34_ask_member (E : RDFEntailment) (n : Nat) (hn : 1 ≤ n) :
    AskAnswer (rdfRegime E) [] [⟨.term (.iri (rdfMember n)), .term (.iri (rdf "type")),
      .term (.iri (rdf "Property"))⟩] :=
  ⟨mkSol [], solution_of_ground _ _ _ _ [] [typeT (.iri (rdfMember n)) (rdf "Property")]
    rfl rfl rfl rfl rfl rfl
    (E.axiomatic _ _ (Or.inr (Or.inl ⟨n, hn, rfl⟩))) (fun x hx => by cases hx)⟩

/-! ## §3.5 Aggregates and Blank Nodes -/

/-- §3.5 data. -/
def g35 : Graph :=
  [ ⟨.bnode "a1", .iri (ex "writes"), .iri (ex "book1")⟩,
    iriT (ex "author2") (ex "writes") (ex "book1"),
    ⟨.bnode "a1", .iri (ex "writesBook"), .iri (ex "book2")⟩,
    iriT (ex "author3") (ex "writesBook") (ex "book2"),
    ⟨.bnode "a4", .iri (ex "writesBook"), .iri (ex "book2")⟩,
    iriT (ex "writesBook") (rdfs "subPropertyOf") (ex "writes") ]
/-- `?author ex:writes ?publication` -/
def bgp35 : BGP := [⟨.var "author", .term (.iri (ex "writes")), .var "publication"⟩]
def sk35Table : List (BNode × IRI) := [("a1", skolNS ++ "a1"), ("a4", skolNS ++ "a4")]

theorem sk35_isSkolemization : IsSkolemization (skolOf sk35Table) g35 bgp35 :=
  isSkolemization_skolOf _ _ _ (fun b => by
    have : g35.bnodes = ["a1", "a1", "a4"] := by decide
    rw [this]; simp [sk35Table]) (by decide) (by decide)

/-- §3.5 "the basic graph pattern matching under RDFS entailment finds five
  solution mappings": μ1..μ5 are all solutions (for every RDFS entailment
  relation; μ3–μ5 via rdfs7).  That they are the only ones is not proved. -/
theorem ex35_rdfs_five (E : RDFSEntailment) :
    ∀ p ∈ [(Term.bnode "a1", ex "book1"), (.iri (ex "author2"), ex "book1"),
           (.bnode "a1", ex "book2"), (.iri (ex "author3"), ex "book2"),
           (.bnode "a4", ex "book2")],
      (rdfsRegime E).solution g35 bgp35 (mkSol [("author", p.1), ("publication", .iri p.2)]) := by
  intro p hp
  have hsk := sk35_isSkolemization
  have hent : ∀ G : Graph, ∀ a : Term, ∀ b : IRI,
      (⟨a, .iri (ex "writes"), .iri b⟩ ∈ G ∨
        (⟨a, .iri (ex "writesBook"), .iri b⟩ ∈ G ∧
         iriT (ex "writesBook") (rdfs "subPropertyOf") (ex "writes") ∈ G)) →
      E.entails G [⟨a, .iri (ex "writes"), .iri b⟩] := by
    intro G a b h
    rcases h with h | ⟨h1, h2⟩
    · exact E.subgraph _ _ (by simpa using h)
    · exact E.rdfs7 G _ _ a (.iri b) h2 h1
  have key : ∀ (a : Term) (b : IRI), a.isLit = false →
      (Term.sk (skolOf sk35Table) a).isBNode = false →
      (⟨a, .iri (ex "writes"), .iri b⟩ ∈ g35 ∨ (⟨a, .iri (ex "writesBook"), .iri b⟩ ∈ g35 ∧
         iriT (ex "writesBook") (rdfs "subPropertyOf") (ex "writes") ∈ g35)) →
      (⟨a.sk (skolOf sk35Table), .iri (ex "writes"), .iri b⟩ ∈ g35.sk (skolOf sk35Table) ∨
        (⟨a.sk (skolOf sk35Table), .iri (ex "writesBook"), .iri b⟩ ∈ g35.sk (skolOf sk35Table) ∧
         iriT (ex "writesBook") (rdfs "subPropertyOf") (ex "writes") ∈ g35.sk (skolOf sk35Table))) →
      c2VocabCheck rdfsVMinus g35 [("author", a), ("publication", .iri b)] = true →
      (rdfsRegime E).solution g35 bgp35 (mkSol [("author", a), ("publication", .iri b)]) := by
    intro a b hl hb h1 h2 hc
    refine solution_of _ _ _ _ _ [⟨a, .iri (ex "writes"), .iri b⟩] _ hsk rfl rfl rfl ?_
      (hent _ _ _ h1) ?_ (hent _ _ _ h2) (c2Vocab_of_check _ _ _ _ hc)
    · simp [Graph.wellFormed, Triple.wellFormed, hl, Term.isIRI]
    · simp only [Graph.ground, Graph.sk, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        Triple.ground, Triple.sk, hb]
      rfl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
  exact key _ _ rfl rfl (by decide) (by decide) (by decide)

/-! ## §4.1 Inconsistencies -/

/-- §4.1 `ex:a ex:b "<"^^rdf:XMLLiteral . ex:b rdfs:range rdf:XMLLiteral .` -/
def g41 : Graph :=
  [ ⟨.iri (ex "a"), .iri (ex "b"), .lit (.typed "<" (rdf "XMLLiteral"))⟩,
    iriT (ex "b") (rdfs "range") (rdf "XMLLiteral") ]

/-- §4.1 "the second triple together with the first one results in an
  inconsistency", hence §4 "an inconsistent graph RDFS entails any consequence". -/
theorem ex41_inconsistent (E : RDFSEntailment) (h : E.illTypedXML "<") :
    ¬ E.consistent g41 ∧ ∀ H, E.entails g41 H :=
  have hi := E.xml_clash g41 (.iri (ex "a")) (ex "b") "<" (by decide) h (by decide)
  ⟨hi, fun H => E.inconsistent_entails _ H hi⟩

/-- §4 Inconsistency row / §4.1.1 "Conditions (C1) and (C2) guarantee, however,
  finiteness even when a system tries to generate all answers without checking
  for consistency": bindings of every RDF-style regime with a vocabulary (C2)
  lie in terms(SG) ∪ V-Minus, whatever the entailment relation (also for
  inconsistent SG). -/
theorem bindings_finite_vocab (E : EntailmentRelation) (V : List IRI) :
    BindingsFinite (RegimeSolution E (C2Vocab V)) := by
  intro SG B
  refine ⟨SG.terms ++ V.map Term.iri, fun μ ⟨_, _, σ, hd, _, _, hc2⟩ v t hv => ?_⟩
  have hvB : v ∈ B.vars := (hd v).mp (by simp [hv])
  rcases hc2 v hvB t hv with h | ⟨i, rfl, hi⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_map_of_mem hi)


/-! ## §5 D-Entailment: canonical literals and Lit(SG) -/

def dec (l : String) : Literal := .typed l (xsd "decimal")

/-- §5.2 "For the above data values, the canonical lexical form is: 100.5"
  (100.5, +100.5, 0100.5, 100.50, 100.500, 100.5000) and "the canonical lexical
  form is: 100 according to XSD 1.1" (100, +100, 0100, 100.0, 100.00, 100.000). -/
theorem ex52_canonical_forms :
    (["100.5", "+100.5", "0100.5", "100.50", "100.500", "100.5000"].all fun l =>
      toyXsd.canonicalLiteral (dec l) == some (dec "100.5")) = true ∧
    (["100", "+100", "0100", "100.0", "100.00", "100.000"].all fun l =>
      toyXsd.canonicalLiteral (dec l) == some (dec "100")) = true := by decide

/-- §5.2 "if "2"^^xsd:integer, "+02"^^xsd:short, and "+2"^^xsd:byte occur in SG
  ... then all three literals contribute "2"^^xsd:decimal to Lit(SG)". -/
theorem ex52_lit_contributions :
    LitSG toyXsd [⟨.iri (ex "s"), .iri (ex "p"), .lit (.typed "2" (xsd "integer"))⟩,
                  ⟨.iri (ex "s"), .iri (ex "p"), .lit (.typed "+02" (xsd "short"))⟩,
                  ⟨.iri (ex "s"), .iri (ex "p"), .lit (.typed "+2" (xsd "byte"))⟩] =
      [dec "2", dec "2", dec "2"] := by decide

/-- §5.2 queried graph. -/
def g52 : Graph :=
  [ ⟨.iri (ex "s"), .iri (ex "p"), .lit (dec "0100.50")⟩,
    ⟨.iri (ex "s"), .iri (ex "p"), .lit (dec "100.00")⟩,
    ⟨.iri (ex "s"), .iri (ex "p"), .lit (.typed "+100" (xsd "short"))⟩ ]
def bgp52 : BGP := [⟨.term (.iri (ex "s")), .term (.iri (ex "p")), .var "x"⟩]

/-- §5.2 "then Lit(SG) contains "100.5"^^xsd:decimal (from the first triple) and
  "100"^^xsd:decimal (from the second and third triple". -/
theorem ex52_LitSG : LitSG toyXsd g52 = [dec "100.5", dec "100", dec "100"] := by decide

/-- §5.1 example: "01"^^xsd:long has canonical literal "1"^^xsd:decimal under
  the XSD 1.1 canonical map (the text lists "1.0"^^xsd:decimal, the XSD 1.0 form;
  see Observations). -/
theorem ex51_canonical_long : toyXsd.canonicalLiteral (.typed "01" (xsd "long")) = some (dec "1") := by
  decide

/-- Decidable check for (C2) of §5.1 on a finite list of bindings. -/
def c2DCheck {Val} (C : CanonicalSetup Val) (SG : Graph) (l : List (Var × Term)) : Bool :=
  l.all fun p => match p.2 with
    | .lit lt => match C.canonicalLiteral lt with
      | some lc => (LitSG C SG).contains lc
      | none => SG.terms.contains p.2
    | t => SG.terms.contains t || inVocabB (dVMinus C.D.names) t

theorem c2D_of_check {Val} (C : CanonicalSetup Val) (SG : Graph) (B : BGP) (l : List (Var × Term))
    (h : c2DCheck C SG l = true) : C2D C SG B (mkSol l) := by
  intro x _ t ht
  have hm := mem_of_lookup l x t ht
  have := List.all_eq_true.mp h _ hm
  cases t with
  | lit lt =>
    simp only at this ⊢
    cases hc : C.canonicalLiteral lt with
    | some lc => simp only [hc] at this; simpa using this
    | none => simp only [hc] at this; exact Or.inl (by simpa using this)
  | iri i =>
    simp only [Bool.or_eq_true] at this
    rcases this with h1 | h1
    · exact Or.inl (by simpa using h1)
    · exact Or.inr ⟨i, rfl, by simpa [inVocabB] using h1⟩
  | bnode b =>
    simp only [Bool.or_eq_true] at this
    rcases this with h1 | h1
    · exact Or.inl (by simpa using h1)
    · simp [inVocabB] at h1

/-- Decidable check that literal bindings are canonical (§5.1 prose). -/
def canonCheck {Val} (C : CanonicalSetup Val) (l : List (Var × Term)) : Bool :=
  l.all fun p => match p.2 with
    | .lit lt => C.canonicalLiteral lt == some lt
    | _ => true

theorem canon_of_check {Val} (C : CanonicalSetup Val) (SG : Graph) (B : BGP) (l : List (Var × Term))
    (h : canonCheck C l = true) : LiteralsCanonical C SG B (mkSol l) := by
  intro x _ lt ht
  have := List.all_eq_true.mp h _ (mem_of_lookup l x _ ht)
  simpa using this

/-- A one-binding solution of the D regime for `ex:s ex:p ?x` over a ground SG. -/
theorem d_solution (C : CanonicalSetup DecVal) (E : DEntailment C) (c2 : C2Cond) (SG : Graph)
    (l0 l : Literal) (v : DecVal) (hSG : SG.bnodes = [])
    (hin : ⟨.iri (ex "s"), .iri (ex "p"), .lit l0⟩ ∈ SG) (h0 : C.D.valueOf l0 = some v)
    (h1 : C.D.valueOf l = some v) (hc2 : c2 SG bgp52 (mkSol [("x", .lit l)])) :
    RegimeSolution E.toEntailmentRelation c2 SG bgp52 (mkSol [("x", .lit l)]) :=
  solution_of_ground _ _ _ _ _ [⟨.iri (ex "s"), .iri (ex "p"), .lit l⟩]
    rfl rfl hSG rfl rfl rfl (E.same_value SG _ _ l0 l v hin h0 h1) hc2

/-- §5.2 "The BGP evaluation yields two answers with ?x binding once to
  "100.5"^^xsd:decimal and once to "100"^^xsd:decimal" — both are solutions of
  the D regime (for every D-entailment relation over the toy map), also under
  the prose-strengthened (C2). -/
theorem ex52_two_answers (E : DEntailment toyXsd) :
    RegimeSolution E.toEntailmentRelation (C2DWithProse toyXsd) g52 bgp52 (mkSol [("x", .lit (dec "100.5"))]) ∧
    RegimeSolution E.toEntailmentRelation (C2DWithProse toyXsd) g52 bgp52 (mkSol [("x", .lit (dec "100"))]) := by
  constructor
  · exact d_solution toyXsd E _ g52 (dec "0100.50") _ _ (by decide) (by decide) rfl (by decide)
      ⟨c2D_of_check _ _ _ _ (by decide), canon_of_check _ _ _ _ (by decide)⟩
  · exact d_solution toyXsd E _ g52 (dec "100.00") _ _ (by decide) (by decide) rfl (by decide)
      ⟨c2D_of_check _ _ _ _ (by decide), canon_of_check _ _ _ _ (by decide)⟩

/-! ### Earlier finding SE-1 reproduced: (C2) of the D table admits all lexical variants -/

/-- "0…0100" with `n` leading zeros. -/
def zeros100 (n : Nat) : String := String.ofList (List.replicate n '0' ++ ['1', '0', '0'])

theorem takeDigits_zeros (n : Nat) (l : List Char) :
    takeDigits (List.replicate n '0' ++ l) =
      (List.replicate n '0' ++ (takeDigits l).1, (takeDigits l).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, takeDigits]
    have : isDigit '0' = true := by decide
    simp [this, ih]

theorem dropWhile_zeros (n : Nat) (l : List Char) :
    (List.replicate n '0' ++ l).dropWhile (· = '0') = l.dropWhile (· = '0') := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

theorem stripSign_of (c : Char) (r : List Char) (h1 : c ≠ '+') (h2 : c ≠ '-') :
    stripSign (c :: r) = (false, c :: r) := by
  unfold stripSign; split <;> simp_all

theorem parseDecimal_zeros100 (n : Nat) :
    parseDecimal (zeros100 n) = some ⟨false, ['1', '0', '0'], []⟩ := by
  have hs : stripSign (List.replicate n '0' ++ ['1', '0', '0']) =
      (false, List.replicate n '0' ++ ['1', '0', '0']) := by
    cases n with
    | zero => rfl
    | succ n => rw [List.replicate_succ, List.cons_append]; exact stripSign_of _ _ (by decide) (by decide)
  have ht : takeDigits (List.replicate n '0' ++ ['1', '0', '0']) =
      (List.replicate n '0' ++ ['1', '0', '0'], []) := by
    rw [takeDigits_zeros]; rfl
  simp only [parseDecimal, zeros100, String.toList_ofList, hs, ht]
  have hne : (List.replicate n '0' ++ ['1', '0', '0']).isEmpty = false := by simp
  simp only [hne, Bool.false_eq_true, ↓reduceIte, mkVal, dropWhile_zeros]
  rfl

theorem canonical_zeros100 (n : Nat) :
    toyXsd.canonicalLiteral (dec (zeros100 n)) = some (dec "100") := by
  have h1 : toyXsd.D.valueOf (dec (zeros100 n)) = toyXsd.D.valueOf (dec "100") := by
    simp only [DatatypeMap.valueOf, dec]
    rw [show toyXsd.D = toyMap from rfl, toyMap_lookup_decimal]
    simp only [Option.bind_some]
    show parseDecimal (zeros100 n) = parseDecimal "100"
    rw [parseDecimal_zeros100]; rfl
  have h2 : toyXsd.canonicalLiteral (dec "100") = some (dec "100") := by decide
  rw [← h2]
  unfold CanonicalSetup.canonicalLiteral
  rw [h1]

theorem zeros100_injective {n m : Nat} (h : zeros100 n = zeros100 m) : n = m := by
  have := congrArg (fun s => s.toList.length) h
  simp [zeros100] at this
  exact this

/-- SE-1 (earlier audit), reproduced on the full model: with SG = `ex:s ex:p
  "100"^^xsd:decimal`, for every n the binding of ?x to "0…0100"^^xsd:decimal
  (n zeros) is a solution of the D regime as written (`C2D`), for every
  D-entailment relation. -/
theorem SE1_D_regime_variants (E : DEntailment toyXsd) (n : Nat) :
    (dRegime toyXsd E).solution [⟨.iri (ex "s"), .iri (ex "p"), .lit (dec "100")⟩] bgp52
      (mkSol [("x", .lit (dec (zeros100 n)))]) := by
  refine d_solution toyXsd E _ _ (dec "100") _ ⟨false, ['1', '0', '0'], []⟩ (by decide) (by decide)
    (by decide) ?_ ?_
  · show (toyMap.lookup (xsd "decimal")).bind (fun d => d.l2v (zeros100 n)) = _
    rw [toyMap_lookup_decimal]; exact parseDecimal_zeros100 n
  · intro x hx t ht
    have := mem_of_lookup _ _ _ ht
    simp at this
    rw [this.2]
    dsimp only
    rw [canonical_zeros100]; dsimp only; decide

/-- Length of the lexical form of a typed literal term (0 otherwise). -/
def lexLen : Term → Nat
  | .lit (.typed l _) => l.toList.length
  | _ => 0

theorem lexLen_le_sum (l : List Term) (t : Term) (h : t ∈ l) : lexLen t ≤ (l.map lexLen).sum := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h; simp; omega

/-- SE-1 consequence: the D regime as written does not have finitely many
  bindings (contradicting §5.2 "which guarantees finiteness of the answers" and
  Appendix C), for every D-entailment relation over the toy map. -/
theorem SE1_D_regime_not_finite (E : DEntailment toyXsd) :
    ¬ BindingsFinite (dRegime toyXsd E).solution := by
  intro h
  obtain ⟨l, hl⟩ := h [⟨.iri (ex "s"), .iri (ex "p"), .lit (dec "100")⟩] bgp52
  let n := (l.map lexLen).sum
  have hmem := hl _ (SE1_D_regime_variants E n) "x" _ rfl
  have := lexLen_le_sum l _ hmem
  simp [lexLen, dec, zeros100] at this
  omega

/-- The §5.1 prose requirement ("all literals in solutions must be the canonical
  representation") rejects every variant with n ≥ 1 ... -/
theorem SE1_prose_rejects (E : DEntailment toyXsd) (n : Nat) (hn : 1 ≤ n) :
    ¬ RegimeSolution E.toEntailmentRelation (C2DWithProse toyXsd)
      [⟨.iri (ex "s"), .iri (ex "p"), .lit (dec "100")⟩] bgp52 (mkSol [("x", .lit (dec (zeros100 n)))]) := by
  intro ⟨_, _, _, _, _, _, _, hpr⟩
  have := hpr "x" (by decide) _ rfl
  rw [canonical_zeros100] at this
  have h := zeros100_injective (m := 0) (by
    simp only [dec, Option.some.injEq, Literal.typed.injEq] at this
    rw [← this.1]; rfl)
  omega

/-- ... and with it, bindings are finite: every binding lies in
  terms(SG) ∪ dV-Minus ∪ Lit(SG). -/
theorem D_prose_bindings_finite {Val} (C : CanonicalSetup Val) (E : EntailmentRelation) :
    BindingsFinite (RegimeSolution E (C2DWithProse C)) := by
  intro SG B
  refine ⟨SG.terms ++ (dVMinus C.D.names).map Term.iri ++ (LitSG C SG).map Term.lit,
    fun μ ⟨_, _, σ, hd, _, _, hc2, hpr⟩ v t hv => ?_⟩
  have hvB : v ∈ B.vars := (hd v).mp (by simp [hv])
  have h2 := hc2 v hvB t hv
  cases t with
  | lit l =>
    have hc := hpr v hvB l hv
    simp only [hc] at h2
    exact List.mem_append_right _ (List.mem_map_of_mem h2)
  | iri i =>
    rcases h2 with h | ⟨j, hj, hm⟩
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · cases hj; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm))
  | bnode b =>
    rcases h2 with h | ⟨j, hj, _⟩
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · cases hj

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
