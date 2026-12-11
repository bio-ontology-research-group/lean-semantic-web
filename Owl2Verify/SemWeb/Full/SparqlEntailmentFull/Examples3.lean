import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples2
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.OwlParse

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples3

  Validation added in the completion pass (December 2026):
  * the Illegal Handling / Inconsistency rows of the regime tables on sample
    situations;
  * §1.1.1 list expansion; §1.3 / Appendix C, the condition-3 example;
  * §3.1 the materialisation note (`_:lit` is never returned); §3.5 the two
    simple-entailment solutions and the COUNT tables; §4.1 the chained
    inconsistency example;
  * §6.2 / §7.3.2 with a canonical datatype mapping that maps integers to
    xsd:int (review NSUE-19: the printed answers fit this admissible choice);
  * Appendix B: the full BGP parser on the examples of §§6.1, 6.4.5, 7.1,
    7.1.3, 7.3.2, 7.4; §7.3.2 as a complete solution of the Direct regime;
  * §8.1 with the Horn-rule instance of the RIF parameters (solution and its
    uniqueness); §8.4.2.2 the query against the RIF-in-RDF encoding;
  * §10 property-path evaluation.
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull

/-! ## Regime tables: Illegal Handling and Inconsistency rows -/

/-- A request with no problem at all. -/
def sitOK : Situation := ⟨true, true, true, true, true, false⟩

theorem standard_query_syntax_error :
    Conforms standardIllegalHandling { sitOK with querySyntaxOK := false } (some .malformedQuery) ∧
    ¬ Conforms standardIllegalHandling { sitOK with querySyntaxOK := false } none ∧
    ¬ Conforms standardIllegalHandling { sitOK with querySyntaxOK := false } (some .queryRequestRefused) := by
  unfold Conforms; decide

theorem standard_graph_syntax_error :
    Conforms standardIllegalHandling { sitOK with graphSyntaxOK := false } (some .queryRequestRefused) ∧
    ¬ Conforms standardIllegalHandling { sitOK with graphSyntaxOK := false } none := by
  unfold Conforms; decide

/-- §4 / §5.1 / §6 Inconsistency rows: an inconsistent active graph does not
  require a fault (MAY), but a fault or warning is permitted. -/
theorem rdfs_inconsistency_may :
    Conforms mayRefuseInconsistency { sitOK with consistent := false } none ∧
    Permitted mayRefuseInconsistency { sitOK with consistent := false } .queryRequestRefused ∧
    Permitted mayRefuseInconsistency { sitOK with consistent := false } .warning := by
  unfold Conforms Permitted; decide

/-- §7.2 Inconsistency row: "the system MUST raise an error". -/
theorem direct_inconsistency_must_error :
    ¬ Conforms OwlDirectBackground.directInconsistency { sitOK with consistent := false } none ∧
    Conforms OwlDirectBackground.directInconsistency { sitOK with consistent := false } (some .error) := by
  unfold Conforms; decide

/-- §7.2 Illegal Handling: a non-DL graph or an illegal query MAY be refused,
  without obligation. -/
theorem direct_illegal_may_refuse :
    Conforms OwlDirectBackground.directIllegalHandling { sitOK with graphLegal := false } none ∧
    Permitted OwlDirectBackground.directIllegalHandling { sitOK with graphLegal := false } .queryRequestRefused ∧
    Conforms OwlDirectBackground.directIllegalHandling { sitOK with queryLegal := false } none := by
  unfold Conforms Permitted; decide

/-! ## §1.1.1 Turtle abbreviations -/

def freshCells (i : Nat) : BNode := ["l0", "l1", "l2"].getD i "z"

/-- "if a Turtle document contains a list of the form ( ex:a ex:b ), it is
  assumed that vocabulary of the queried graph contains rdf:first, rdf:rest,
  and rdf:nil because the expanded form of the list is [ rdf:first ex:a;
  rdf:rest [ rdf:first ex:b; rdf:rest rdf:nil ] ]". -/
theorem ex111_list_expansion :
    expandCollection freshCells 0 [.iri (ex "a"), .iri (ex "b")] =
      (.bnode "l0",
       [⟨.bnode "l0", .iri (rdf "first"), .iri (ex "a")⟩, ⟨.bnode "l0", .iri (rdf "rest"), .bnode "l1"⟩,
        ⟨.bnode "l1", .iri (rdf "first"), .iri (ex "b")⟩, ⟨.bnode "l1", .iri (rdf "rest"), .iri (rdf "nil")⟩]) ∧
    [Term.iri (rdf "first"), .iri (rdf "rest"), .iri (rdf "nil")].all
      (fun t => (expandCollection freshCells 0 [.iri (ex "a"), .iri (ex "b")]).2.vocab.contains t) = true ∧
    TurtlePred.a.expand = .iri (rdf "type") := by
  decide

/-! ## A general lemma: bound blank nodes come from the scoping graph -/

theorem pos_of_mem_vars {B : BGP} {x : Var} (h : x ∈ B.vars) :
    ∃ tp ∈ B, tp.s = .var x ∨ tp.p = .var x ∨ tp.o = .var x := by
  simp only [BGP.vars, BGP.pterms, List.mem_filterMap, List.mem_flatMap] at h
  obtain ⟨a, ⟨tp, htp, ha⟩, hf⟩ := h
  have hax : a = .var x := by
    cases a with
    | var v => simp at hf; rw [hf]
    | term t => simp at hf
  subst hax
  simp only [TriplePattern.pterms, List.mem_cons, List.mem_nil_iff, or_false] at ha
  exact ⟨tp, htp, by rcases ha with h | h | h <;> simp [h]⟩

theorem toTriple?_eq {tp : TriplePattern} {tr : Triple} (h : tp.toTriple? = some tr) :
    tp.s = .term tr.s ∧ tp.p = .term tr.p ∧ tp.o = .term tr.o := by
  obtain ⟨s, p, o⟩ := tp
  cases s <;> cases p <;> cases o <;> simp_all [TriplePattern.toTriple?, PTerm.toTerm?] <;>
    (subst h; simp)

theorem Term.sk_bnode_none (sk : SkolemMap) (b : BNode) (h : sk b = none) :
    (Term.bnode b).sk sk = .bnode b := by simp [Term.sk, h]

/-- In every solution of an RDF-style regime, a variable bound to a blank node
  is bound to a blank node of the scoping graph ((C1): sk(P(BGP)) must be
  ground, and sk is defined exactly on the blank nodes of SG).  This is the
  formal content of §3.1 "the only blank nodes that can be used in the range of
  μ are _:c and _:d" and of the materialisation note ("_:lit is not returned"). -/
theorem solution_bnode_mem (E : EntailmentRelation) (c2 : C2Cond) (sk : SkolemMap) (SG : Graph)
    (B : BGP) (μ : SolMap) (hsk : IsSkolemization sk SG B) (h : Solution E c2 sk SG B μ)
    (x : Var) (b : BNode) (hxB : x ∈ B.vars) (hx : μ x = some (.bnode b)) : b ∈ SG.bnodes := by
  obtain ⟨σ, _, _, ⟨G', hi, hg, _⟩, _⟩ := h
  obtain ⟨tp, htp, hpos⟩ := pos_of_mem_vars hxB
  obtain ⟨tr, htr, htt⟩ := mem_toGraph hi (List.mem_map_of_mem htp : applyTP μ σ tp ∈ applyP μ σ B)
  have hgr : (tr.sk sk).ground = true := by
    have : tr.sk sk ∈ G'.sk sk := List.mem_map_of_mem htr
    exact List.all_eq_true.mp hg _ this
  have heq := toTriple?_eq htt
  apply (hsk.1 b).mp
  cases hb : sk b with
  | some _ => rfl
  | none =>
    exfalso
    rcases hpos with hp | hp | hp
    · have h1 := heq.1
      simp only [applyTP, hp, applyPT, hx, PTerm.term.injEq] at h1
      simp [Triple.ground, Triple.sk, ← h1, Term.sk_bnode_none sk b hb, Term.isBNode] at hgr
    · have h1 := heq.2.1
      simp only [applyTP, hp, applyPT, hx, PTerm.term.injEq] at h1
      simp [Triple.ground, Triple.sk, ← h1, Term.sk_bnode_none sk b hb, Term.isBNode] at hgr
    · have h1 := heq.2.2
      simp only [applyTP, hp, applyPT, hx, PTerm.term.injEq] at h1
      simp [Triple.ground, Triple.sk, ← h1, Term.sk_bnode_none sk b hb, Term.isBNode] at hgr

/-! ## §3.1 Materialisation note -/

/-- §3.1 graph `ex:s ex:p "<a/>"^^rdf:XMLLiteral .` -/
def g31lit : Graph := [⟨.iri (ex "s"), .iri (ex "p"), .lit (.typed "<a/>" (rdf "XMLLiteral"))⟩]
def bgpLit : BGP := [tpVar "x" (rdf "type") (rdfs "Literal")]

/-- §3.1 "The blank node _:lit is not returned because it is not part of the
  queried graph. The Skolem function is, therefore, not defined for _:lit and a
  solution that maps x to _:lit will not yield a ground triple as required by
  (C1)" — for every entailment relation (in particular every RDFS one) and
  every (C2); literal bindings are excluded by well-formedness (§3.3). -/
theorem ex31_lit_not_returned (E : EntailmentRelation) (c2 : C2Cond) (μ : SolMap)
    (h : RegimeSolution E c2 g31lit bgpLit μ) :
    (∀ b, μ "x" ≠ some (.bnode b)) ∧ (∀ l, μ "x" ≠ some (.lit l)) := by
  obtain ⟨sk, hsk, hs⟩ := h
  refine ⟨fun b hb => ?_, fun l hl => ?_⟩
  · have := solution_bnode_mem E c2 sk _ _ μ hsk hs "x" b (by decide) hb
    rw [show g31lit.bnodes = [] by decide] at this
    exact absurd this (List.not_mem_nil)
  · exact no_literal_subject E c2 sk g31lit bgpLit μ "x" _ (List.mem_singleton_self _) rfl hs l hl

/-! ## §1.3 / Appendix C: the condition-3 example -/

/-- Appendix C: "Assume SG contains the triples: ex:s ex:p _:b1 . _:b2 ex:p ex:o". -/
def gC3 : Graph := [⟨.iri (ex "s"), .iri (ex "p"), .bnode "b1"⟩, ⟨.bnode "b2", .iri (ex "p"), .iri (ex "o")⟩]
def bgpC3 : BGP := [⟨.var "x", .term (.iri (ex "p")), .var "y"⟩]

/-- "This is clearly not the case because SG does not entail ex:s ex:p _:1 .
  _:1 ex:p ex:o" (simple entailment). -/
theorem appC_cond3_not_entailed :
    ¬ simpleEntails gC3 (gC3 ++ [⟨.iri (ex "s"), .iri (ex "p"), .bnode "1"⟩,
      ⟨.bnode "1", .iri (ex "p"), .iri (ex "o")⟩]) := by
  intro ⟨σ, h⟩
  have h1 := h ⟨.iri (ex "s"), .iri (ex "p"), .bnode "1"⟩ (by simp)
  have h2 := h ⟨.bnode "1", .iri (ex "p"), .iri (ex "o")⟩ (by simp)
  simp only [gC3, Triple.inst, Term.inst, List.mem_cons, List.mem_nil_iff, or_false,
    Triple.mk.injEq] at h1 h2
  rcases h1 with ⟨-, -, h1⟩ | ⟨h1, -, -⟩ <;> rcases h2 with ⟨h2, -, -⟩ | ⟨h2, -, h2'⟩ <;>
    simp_all

/-- "although both of the triples in the above example are possible solutions,
  these are not part of the actual solutions": P1 (x/ex:s, y/_:1) is a possible
  solution under simple entailment, but no solution binds y to _:1, for any
  Skolemization and any (C2). -/
theorem appC_cond3_possible_not_solution :
    PossibleSolution simpleRelation gC3 bgpC3 (mkSol [("x", .iri (ex "s")), ("y", .bnode "1")]) ∧
    ∀ (sk : SkolemMap) (c2 : C2Cond) (μ : SolMap), IsSkolemization sk gC3 bgpC3 →
      Solution simpleRelation c2 sk gC3 bgpC3 μ → μ "y" ≠ some (.bnode "1") := by
  refine ⟨⟨domEq_mkSol _ _ (by decide), InstMap.empty, by
      rw [show bgpC3.bnodes = [] by decide]; exact instDomEq_empty_nil,
      [⟨.iri (ex "s"), .iri (ex "p"), .bnode "1"⟩], by decide, by decide,
      ⟨fun b => if b = "1" then .bnode "b1" else .bnode b, by decide⟩⟩, ?_⟩
  intro sk c2 μ hsk hs hy
  have := solution_bnode_mem simpleRelation c2 sk gC3 bgpC3 μ hsk hs "y" "1" (by decide) hy
  rw [show gC3.bnodes = ["b1", "b2"] by decide] at this
  simp at this

/-! ## §3.5 Aggregates: simple entailment finds exactly two solutions -/

/-- §3.5 "Under simple and RDF entailment, basic graph pattern matching finds two
  solutions: μ1 (_:a1, ex:book1), μ2 (ex:author2, ex:book1)" — the simple
  entailment part: every solution is one of the two (any Skolemization, any (C2)). -/
theorem ex35_simple_two (c2 : C2Cond) (μ : SolMap) (h : RegimeSolution simpleRelation c2 g35 bgp35 μ) :
    (μ "author" = some (.bnode "a1") ∨ μ "author" = some (.iri (ex "author2"))) ∧
    μ "publication" = some (.iri (ex "book1")) := by
  obtain ⟨sk, hsk, σ, hd, ⟨_, G0, hi0, _, he0⟩, hc1, _⟩ := h
  obtain ⟨ta, hta⟩ := Option.isSome_iff_exists.mp ((hd "author").mpr (by decide))
  obtain ⟨tq, htq⟩ := Option.isSome_iff_exists.mp ((hd "publication").mpr (by decide))
  have hP : ∀ G', InstGraph μ σ bgp35 G' → G' = [⟨ta, .iri (ex "writes"), tq⟩] := by
    intro G' hG
    simp [InstGraph, applyP, applyTP, applyPT, bgp35, hta, htq, BGP.toGraph?,
      TriplePattern.toTriple?, PTerm.toTerm?, List.mapM, List.mapM.loop] at hG
    exact hG.symm
  have hb : g35.bnodes = ["a1", "a1", "a4"] := by decide
  obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp ((hsk.1 "a1").mpr (by rw [hb]; simp))
  obtain ⟨k4, hk4⟩ := Option.isSome_iff_exists.mp ((hsk.1 "a4").mpr (by rw [hb]; simp))
  have hf1 := (hsk.2.2 "a1" k1 hk1).1
  have hf4 := (hsk.2.2 "a4" k4 hk4).1
  have hvoc : ∀ k, Term.iri k ∉ g35.vocab → k ≠ ex "author2" ∧ k ≠ ex "book1" := by
    intro k hk
    refine ⟨?_, ?_⟩ <;> (intro hk'; subst hk'; exact hk (by decide))
  obtain ⟨G', hi, hg, he⟩ := hc1
  have hG' := hP G' hi
  subst hG'
  have hm := (simpleEntails_ground_iff _ _ hg).mp he
  have hm1 := hm _ (List.mem_cons_self ..)
  simp only [g35, iriT, Graph.sk, List.map_cons, List.map_nil, Triple.sk, Term.sk, hk1, hk4,
    List.mem_cons, List.mem_nil_iff, or_false, Triple.mk.injEq] at hm1
  -- the possible-solution witness (unSkolemised)
  have hG0 := hP G0 hi0
  subst hG0
  obtain ⟨σ', he'⟩ := he0
  have he1 := he' _ (List.mem_cons_self ..)
  simp only [g35, iriT, Triple.inst, Term.inst, List.mem_cons, List.mem_nil_iff, or_false,
    Triple.mk.injEq] at he1
  have hpub : μ "publication" = some (.iri (ex "book1")) := by
    rw [htq]
    rcases hm1 with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
    all_goals first
      | (exact absurd h3 (by decide))
      | (cases tq with
          | iri i => simp at h3; rw [h3]
          | lit l => simp at h3
          | bnode z =>
            cases hz : sk z with
            | none => simp [hz] at h3
            | some k =>
              simp [hz] at h3; subst h3
              exact absurd rfl (hvoc _ (hsk.2.2 z _ hz).1).2)
  refine ⟨?_, hpub⟩
  rw [hta]
  rcases hm1 with ⟨h3, -, -⟩ | ⟨h3, -, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
  all_goals try (exact absurd h3 (by decide))
  · -- sk(ta) = skol a1
    cases ta with
    | iri i =>
      simp at h3; subst h3
      rcases he1 with ⟨h4, -, -⟩ | ⟨h4, -, -⟩ | ⟨-, h4, -⟩ | ⟨-, h4, -⟩ | ⟨-, h4, -⟩ | ⟨-, h4, -⟩
      all_goals try (exact absurd h4 (by decide))
      · simp at h4
      · simp at h4; exact absurd h4 (hvoc _ hf1).1
    | lit l => simp at h3
    | bnode z =>
      cases hz : sk z with
      | none => simp [hz] at h3
      | some k =>
        simp [hz] at h3; subst h3
        have := hsk.2.1 z "a1" _ hz hk1
        subst this; exact Or.inl rfl
  · -- sk(ta) = ex:author2
    cases ta with
    | iri i => simp at h3; rw [h3]; exact Or.inr rfl
    | lit l => simp at h3
    | bnode z =>
      cases hz : sk z with
      | none => simp [hz] at h3
      | some k =>
        simp [hz] at h3; subst h3
        exact absurd rfl (hvoc _ (hsk.2.2 z _ hz).1).1

/-- `COUNT(?author)` grouped by `?publication` over a list of (author,
  publication) solutions. -/
def countAuthors (sols : List (Term × Term)) (pub : Term) : Nat := (sols.filter fun p => p.2 == pub).length

/-- §3.5 result tables: under simple entailment ex:book1 has 2 authors; under
  RDFS ex:book1 has 2 and ex:book2 has 3 (each solution of the BGP counted once). -/
theorem ex35_counts :
    countAuthors [(.bnode "a1", .iri (ex "book1")), (.iri (ex "author2"), .iri (ex "book1"))]
      (.iri (ex "book1")) = 2 ∧
    countAuthors [(.bnode "a1", .iri (ex "book1")), (.iri (ex "author2"), .iri (ex "book1")),
      (.bnode "a1", .iri (ex "book2")), (.iri (ex "author3"), .iri (ex "book2")),
      (.bnode "a4", .iri (ex "book2"))] (.iri (ex "book1")) = 2 ∧
    countAuthors [(.bnode "a1", .iri (ex "book1")), (.iri (ex "author2"), .iri (ex "book1")),
      (.bnode "a1", .iri (ex "book2")), (.iri (ex "author3"), .iri (ex "book2")),
      (.bnode "a4", .iri (ex "book2"))] (.iri (ex "book2")) = 3 := by decide

/-! ## §4.1 the chained inconsistency example -/

def xmlLt : Term := .lit (.typed "<" (rdf "XMLLiteral"))

/-- §4.1 triples (1)–(4). -/
def g41c : Graph :=
  [ iriT (ex "a") (rdfs "subClassOf") (rdfs "Literal"), iriT (ex "b") (rdfs "range") (ex "a"),
    iriT (ex "c") (rdfs "subPropertyOf") (ex "b"), ⟨.iri (ex "d"), .iri (ex "c"), xmlLt⟩ ]

/-- §4.1 "(5) ex:d ex:b "<"^^rdf:XMLLiteral (rule rdfs7 on (3), (4)); (6)
  "<"^^rdf:XMLLiteral rdf:type ex:a (rule rdfs3 on (2), (5)); (7)
  "<"^^rdf:XMLLiteral rdf:type rdfs:Literal (rule rdfs9 on (1), (6)). At this
  point, the inconsistency can be detected" — for every RDFS entailment relation
  for which "<" is an ill-typed XML literal. -/
theorem ex41_chained (E : RDFSEntailment) (h : E.illTypedXML "<") :
    E.entails g41c [⟨xmlLt, .iri (rdf "type"), .iri (rdfs "Literal")⟩] ∧ ¬ E.consistent g41c ∧
    ∀ H, E.entails g41c H := by
  let t5 : Triple := ⟨.iri (ex "d"), .iri (ex "b"), xmlLt⟩
  let t6 : Triple := ⟨xmlLt, .iri (rdf "type"), .iri (ex "a")⟩
  let t7 : Triple := ⟨xmlLt, .iri (rdf "type"), .iri (rdfs "Literal")⟩
  have e5 : E.entails g41c [t5] := E.rdfs7 g41c (ex "c") (ex "b") _ _ (by decide) (by decide)
  have e6 : E.entails (t5 :: g41c) [t6] :=
    E.rdfs3 _ (ex "b") (.iri (ex "a")) (.iri (ex "d")) xmlLt (by decide) (by decide)
  have e7 : E.entails (t6 :: t5 :: g41c) [t7] :=
    E.rdfs9 _ (.iri (ex "a")) xmlLt (.iri (rdfs "Literal")) (by decide) (by decide)
  have e7' : E.entails (t5 :: g41c) [t7] := E.cut _ _ t6 (by decide) e6 e7
  have e7'' : E.entails g41c [t7] := E.cut _ _ t5 (by decide) e5 e7'
  have hi := E.xml_not_literal g41c "<" h e7''
  exact ⟨e7'', hi, fun H => E.inconsistent_entails _ H hi⟩

/-! ## NSUE-19: a canonical datatype mapping that maps integers to xsd:int

  §5.1 leaves the canonical datatype mapping to the system ("one can, for
  example, use the primitive type").  With integral values mapped to xsd:int
  (value ranges are not modelled in the toy map), the bindings printed in §6.2
  and §7.3.2 ("6"^^xsd:int) satisfy (C2). -/

theorem toyMap_lookup_int : toyMap.lookup (xsd "int") = some dtInteger := by
  simp [DatatypeMap.lookup, toyMap, integerTypeNames, xsd, xsdNS]

def intCanonOf (dt : IRI) (v : DecVal) : Option String :=
  if dt = xsd "int" ∧ parseInteger (canonDecimal v) = some v then some (canonDecimal v) else toyCanonOf dt v

def intCanonDt (v : DecVal) : Option IRI :=
  if parseInteger (canonDecimal v) = some v then some (xsd "int") else toyCanonDt v

def toyXsdInt : CanonicalSetup DecVal where
  D := toyMap
  canonOf := intCanonOf
  canonDt := intCanonDt
  canonOf_inverse := fun dt v s h => by
    unfold intCanonOf at h
    split at h
    · rename_i hc
      obtain ⟨hdt, hp⟩ := hc
      cases h
      exact ⟨dtInteger, by rw [hdt]; exact toyMap_lookup_int, hp⟩
    · exact toyXsd.canonOf_inverse dt v s h
  canonDt_spec := fun v dc h => by
    unfold intCanonDt at h
    split at h
    · rename_i hp
      cases h
      exact ⟨dtInteger, toyMap_lookup_int, canonDecimal v, hp⟩
    · exact toyXsd.canonDt_spec v dc h

/-- §6.2 "returns one answer with binding "6"^^xsd:int for l": a solution of the
  RDF-Based regime with this canonical datatype mapping. -/
theorem ex62_int_answer (E : OWLRDFBasedEntailment toyXsdInt) :
    (owlRdfBasedRegime toyXsdInt E).solution g62 bgp62 (mkSol [("l", .lit (.typed "6" (xsd "int")))]) :=
  solution_of_ground _ _ _ _ _ [⟨.iri (ex "x"), .iri (owl "differentFrom"), .lit (.typed "6" (xsd "int"))⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (E.different_value g62 _ (dec "5") (.typed "6" (xsd "int")) ⟨false, ['5'], []⟩ ⟨false, ['6'], []⟩
      (by decide) (by decide) (by decide) (by decide))
    (c2Lit_of_check _ _ _ _ _ (by decide))

/-- §7.3.2 with this mapping: "6"^^xsd:int is not in Lit(SG) for the ontology
  about ex:Peter alone, and is after Mary's assertion is added. -/
theorem ex732_LitSG_int :
    Literal.typed "6" (xsd "int") ∉ LitSG toyXsdInt g732 ∧ Literal.typed "7" (xsd "int") ∉ LitSG toyXsdInt g732 ∧
    Literal.typed "6" (xsd "int") ∈ LitSG toyXsdInt g732Mary := by decide

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
