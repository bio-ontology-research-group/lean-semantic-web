import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.OwlDirect
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Rif

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples2

  Validation, Sections 6–10 and Appendices B and C, plus the reproduction of the
  earlier audit's finding SE-2 (unbounded multiplicities) on the full model.
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull

/-! ## §6 OWL 2 RDF-Based Semantics -/

/-- Decidable check for (C2) of §6 on a finite list of bindings. -/
def c2LitCheck {Val} (C : CanonicalSetup Val) (VMinus : List IRI) (SG : Graph) (l : List (Var × Term)) : Bool :=
  l.all fun p => match p.2 with
    | .lit lt => (LitSG C SG).contains lt
    | t => SG.terms.contains t || inVocabB VMinus t

theorem c2Lit_of_check {Val} (C : CanonicalSetup Val) (VMinus : List IRI) (SG : Graph) (B : BGP)
    (l : List (Var × Term)) (h : c2LitCheck C VMinus SG l = true) : C2Lit C VMinus SG B (mkSol l) := by
  intro x _ t ht
  have hm := mem_of_lookup l x t ht
  have := List.all_eq_true.mp h _ hm
  cases t with
  | lit lt => simpa using this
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

/-- §6.2 ontology `ex:x owl:sameAs "5"^^xsd:decimal .` plus
  `ex:Mary ex:hasAge "6"^^xsd:int .` -/
def g62 : Graph :=
  [ ⟨.iri (ex "x"), .iri (owl "sameAs"), .lit (dec "5")⟩,
    ⟨.iri (ex "Mary"), .iri (ex "hasAge"), .lit (.typed "6" (xsd "int"))⟩ ]
/-- `SELECT ?l WHERE { ex:x owl:differentFrom ?l .}` -/
def bgp62 : BGP := [⟨.term (.iri (ex "x")), .term (.iri (owl "differentFrom")), .var "l"⟩]

/-- §6.2 "Then the query no longer has an empty answer": with the toy datatype
  map (canonical datatype = primitive type), the answer that satisfies (C2) is
  "6"^^xsd:decimal, the canonical literal of "6"^^xsd:int ... -/
theorem ex62_answer (E : OWLRDFBasedEntailment toyXsd) :
    (owlRdfBasedRegime toyXsd E).solution g62 bgp62 (mkSol [("l", .lit (dec "6"))]) :=
  solution_of_ground _ _ _ _ _ [⟨.iri (ex "x"), .iri (owl "differentFrom"), .lit (dec "6")⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (E.different_value g62 _ (dec "5") (dec "6") ⟨false, ['5'], []⟩ ⟨false, ['6'], []⟩
      (by decide) (by decide) (by decide) (by decide))
    (c2Lit_of_check _ _ _ _ _ (by decide))

/-- ... while the binding "6"^^xsd:int stated in §6.2 ("returns one answer with
  binding "6"^^xsd:int for l") fails (C2) under this canonical datatype mapping
  (see Observations). -/
theorem ex62_int_binding_fails_C2 :
    ¬ C2Lit toyXsd owl2VMinus g62 bgp62 (mkSol [("l", .lit (.typed "6" (xsd "int")))]) := by
  intro h
  have := h "l" (by decide) _ rfl
  revert this; decide

/-- §6.4.5 ontology (with the triple `_:o1 rdf:type owl:ontology` as printed). -/
def g645 : Graph :=
  [ ⟨.bnode "o1", .iri (rdf "type"), .iri (owl "ontology")⟩,
    iriT (ex "C") (rdf "type") (owl "Class"), iriT (ex "D") (rdf "type") (owl "Class"),
    iriT (ex "C") (rdfs "subClassOf") (ex "D"), iriT (ex "D") (rdfs "subClassOf") (ex "C") ]
/-- `SELECT ?rel WHERE { ex:C ?rel ex:D . }` -/
def bgp645 : BGP := [⟨.term (.iri (ex "C")), .var "rel", .term (.iri (ex "D"))⟩]
def sk645Table : List (BNode × IRI) := [("o1", skolNS ++ "o1")]

theorem sk645_isSkolemization : IsSkolemization (skolOf sk645Table) g645 bgp645 :=
  isSkolemization_skolOf _ _ _ (fun b => by
    have : g645.bnodes = ["o1"] := by decide
    rw [this]; simp [sk645Table]) (by decide) (by decide)

/-- §6.4.5 "the query ... has the answers rdfs:subClassOf, owl:equivalentClass"
  (for every OWL 2 RDF-Based entailment relation validating scm-eqc2). -/
theorem ex645_answers {Val} (C : CanonicalSetup Val) (E : OWLRDFBasedEntailment C) :
    (owlRdfBasedRegime C E).solution g645 bgp645 (mkSol [("rel", .iri (rdfs "subClassOf"))]) ∧
    (owlRdfBasedRegime C E).solution g645 bgp645 (mkSol [("rel", .iri (owl "equivalentClass"))]) := by
  constructor
  · refine solution_of _ _ _ _ _ [iriT (ex "C") (rdfs "subClassOf") (ex "D")] _ sk645_isSkolemization
      (by decide) (by decide) (by decide) (by decide) (E.subgraph _ _ (by decide)) (by decide)
      (E.subgraph _ _ (by decide)) ?_
    intro x _ t ht
    have := mem_of_lookup _ _ _ ht; simp at this; rw [this.2]; dsimp only
    exact Or.inl (by decide)
  · refine solution_of _ _ _ _ _ [iriT (ex "C") (owl "equivalentClass") (ex "D")] _ sk645_isSkolemization
      (by decide) (by decide) (by decide) (by decide)
      (E.scm_eqc2 _ _ _ (by decide) (by decide)) (by decide)
      (E.scm_eqc2 _ _ _ (by decide) (by decide)) ?_
    intro x _ t ht
    have := mem_of_lookup _ _ _ ht; simp at this; rw [this.2]; dsimp only
    exact Or.inr ⟨_, rfl, by decide⟩

/-- §6.4.5 prints `owl:ontology`, which is not an OWL 2 RDF-Based vocabulary
  term (the class is `owl:Ontology`). -/
theorem ex645_owl_ontology_lowercase :
    owl "ontology" ∉ owlLocalNames.map owl ∧ owl "Ontology" ∈ owlLocalNames.map owl := by decide

/-! ## §7 OWL 2 Direct Semantics: typing and BGP parsing (Appendix B) -/

/-- §7.1.3 a variable declared with two types violates the typing constraints. -/
theorem ex713_typing_violation :
    satisfiesTyping [tpVar "x" (rdf "type") (owl "Class"), tpVar "x" (rdf "type") (owl "ObjectProperty")]
      = false ∧
    satisfiesTyping [tpVar "x" (rdf "type") (owl "Class"), tpVar "x" (rdf "type") (owl "Class")] = true := by
  decide

def bgpXpY : BGP := [⟨.var "x", .term (.iri (ex "p")), .var "y"⟩]

/-- §7.1.3 "the BGP of the query SELECT ?x WHERE { ?x ex:p ?y } is parsed into
  ObjectPropertyAssertion(ex:p ?x ?y) if ex:p is declared as an object property
  in the queried ontology and into DataPropertyAssertion(ex:p ?x ?y) if ex:p is
  declared as a data property." -/
theorem ex713_disambiguation :
    parseFragment "o" [(.objectProperty, ex "p")] bgpXpY =
      some [.objectPropertyAssertion (.iri (ex "p")) (.var "x") (.var "y")] ∧
    parseFragment "o" [(.dataProperty, ex "p")] bgpXpY =
      some [.dataPropertyAssertion (.iri (ex "p")) (.var "x") (.var "y")] := by decide

/-- §7.1.3 `SELECT ?s ?p ?o WHERE { ?s ?p ?o }` without typing information
  cannot be disambiguated (CP 4: "It MUST be possible to disambiguate all IRIs
  and variables"), hence is not legal. -/
theorem ex713_spo_illegal :
    parseFragment "o" [] [⟨.var "s", .var "p", .var "o"⟩] = none := by decide

/-- Variable typing makes a class variable usable: `?c rdf:type owl:Class .
  ex:a rdf:type ?c` parses to a declaration and ClassAssertion(?c ex:a). -/
theorem ex713_class_variable :
    parseFragment "o" [] [tpVar "c" (rdf "type") (owl "Class"),
      ⟨.term (.iri (ex "a")), .term (.iri (rdf "type")), .var "c"⟩] =
    some [.declaration .class_ (.var "c"), .classAssertion (.var "c") (.named (ex "a"))] := by decide

/-- CP 4 "Variables that are not declared as being of some type occur either
  only in individual positions or only in literal positions; otherwise BGP is
  not legal". -/
theorem exCP4_mixed_positions :
    parseFragment "o" [(.objectProperty, ex "op"), (.dataProperty, ex "dp")]
      [⟨.term (.iri (ex "a")), .term (.iri (ex "op")), .var "z"⟩,
       ⟨.term (.iri (ex "b")), .term (.iri (ex "dp")), .var "z"⟩] = none := by decide

/-- §7.4 the higher-order query (variable in the position of a quantifier) "will,
  however, be illegal since such queries cannot be mapped to OWL objects". -/
theorem ex74_higher_order_illegal :
    parseFragment "o" [(.objectProperty, ex "hasBrother"), (.class_, ex "Person")]
      [⟨.term (.iri (ex "Peter")), .term (.iri (rdf "type")), .term (.bnode "r")⟩,
       ⟨.term (.bnode "r"), .term (.iri (rdf "type")), .term (.iri (owl "Restriction"))⟩,
       ⟨.term (.bnode "r"), .term (.iri (owl "onProperty")), .term (.iri (ex "hasBrother"))⟩,
       ⟨.term (.bnode "r"), .var "x", .term (.iri (ex "Person"))⟩] = none := by decide

/-- CP 1 adds an ontology header when there is none. -/
theorem exCP1 : CP1 "o" bgpXpY = bgpXpY ++
    [⟨.term (.bnode "o"), .term (.iri (rdf "type")), .term (.iri (owl "Ontology"))⟩] := by decide

/-- Appendix B structural equivalence: unordered associations ignore order,
  ordered ones do not need to. -/
theorem exB_structEq_unordered :
    StructEq (.unordered [.atom "a", .var "x"]) (.unordered [.var "x", .atom "a"]) := by
  refine .unordered _ _ ?_ ?_
  · exact .cons _ _ _ (.tail _ _ _ (.head _ _ _ (.atom "a")))
      (.cons _ _ _ (.head _ _ _ (.var "x")) (.nil _))
  · exact .cons _ _ _ (.tail _ _ _ (.head _ _ _ (.var "x")))
      (.cons _ _ _ (.head _ _ _ (.atom "a")) (.nil _))

theorem exB_structEq_ordered_not :
    ¬ StructEq (.ordered [.atom "a", .var "x"]) (.ordered [.var "x", .atom "a"]) := by
  intro h
  cases h with
  | orderedCons _ _ _ _ h1 _ => cases h1

/-- §7.3.2 ontology: ex:Peter with DataExactCardinality(2 ex:dp
  DatatypeRestriction(xsd:int xsd:minExclusive "5"^^xsd:int xsd:maxExclusive
  "8"^^xsd:int)), as the Turtle of §7.3.2 (list cells as blank nodes). -/
def g732 : Graph :=
  let t (s p o : Term) : Triple := ⟨s, p, o⟩
  [ t (.iri (ex "Peter")) (.iri (rdf "type")) (.bnode "r"),
    t (.bnode "r") (.iri (rdf "type")) (.iri (owl "Restriction")),
    t (.bnode "r") (.iri (owl "onProperty")) (.iri (ex "dp")),
    t (.bnode "r") (.iri (owl "qualifiedCardinality")) (.lit (.typed "2" (xsd "nonNegativeInteger"))),
    t (.bnode "r") (.iri (owl "onDataRange")) (.bnode "dr"),
    t (.bnode "dr") (.iri (rdf "type")) (.iri (rdfs "Datatype")),
    t (.bnode "dr") (.iri (owl "onDatatype")) (.iri (xsd "int")),
    t (.bnode "dr") (.iri (owl "withRestrictions")) (.bnode "l1"),
    t (.bnode "l1") (.iri (rdf "first")) (.bnode "f1"),
    t (.bnode "l1") (.iri (rdf "rest")) (.bnode "l2"),
    t (.bnode "l2") (.iri (rdf "first")) (.bnode "f2"),
    t (.bnode "l2") (.iri (rdf "rest")) (.iri (rdf "nil")),
    t (.bnode "f1") (.iri (xsd "minExclusive")) (.lit (.typed "5" (xsd "int"))),
    t (.bnode "f2") (.iri (xsd "maxExclusive")) (.lit (.typed "8" (xsd "int"))) ]

def g732Mary : Graph := g732 ++ [⟨.iri (ex "Mary"), .iri (ex "dp"), .lit (.typed "6" (xsd "int"))⟩]

/-- §7.3.2 "If the values 6 and 7 do not occur in other axioms, then restriction
  (C2) prevents such possible answers": neither 6 nor 7 is in Lit(SG) (in any
  datatype); after adding Mary's assertion, the value 6 is — as the canonical
  literal "6"^^xsd:decimal under the toy map, not as "6"^^xsd:int (see
  Observations). -/
theorem ex732_LitSG :
    (LitSG toyXsd g732).all (fun l => l != dec "6" && l != dec "7" && l != .typed "6" (xsd "int")) = true ∧
    dec "6" ∈ LitSG toyXsd g732Mary ∧ Literal.typed "6" (xsd "int") ∉ LitSG toyXsd g732Mary := by
  decide

/-! ## §8 RIF Core -/

open RifFrag in
/-- §8.1 Class_Membership rule: `?Y[ex:isFatherOf -> ?X] :- And(?X[ex:isChildOf -> ?Y] ?Y[rdf:type -> ex:Male])`. -/
def classMembershipRule : Rule :=
  { head := ⟨.var "Y", .const (.iri (ex "isFatherOf")), .var "X"⟩,
    body := [⟨.var "X", .const (.iri (ex "isChildOf")), .var "Y"⟩,
             ⟨.var "Y", .const (.iri (rdf "type")), .const (.iri (ex "Male"))⟩] }

/-- §8.1 data (1)–(4). -/
def g81 : Graph :=
  [ iriT (ex "Adrian") (ex "isChildOf") (ex "Uwe"), iriT (ex "Adrian") (rdf "type") (ex "Male"),
    iriT (ex "Uwe") (rdf "type") (ex "Male"),
    iriT "Class_Membership_rule.rifps" rifUsedWithProfile simpleProfile ]

/-- §8.4.1 applied to the §8.1 graph: G is treated as Document(Imports(R1')
  Imports(G' Simple)) with G' = statements (1)–(3). -/
theorem ex81_treatAsRuleset :
    treatAsRuleset g81 = [.doc "Class_Membership_rule.rifps", .graph (g81.take 3) simpleProfile] := by
  decide

/-- §8.1 "producing the single solution ex:Uwe ex:isFatherOf ex:Adrian" — the
  triple is in the least model computed by forward chaining (and nothing else
  with predicate ex:isFatherOf). -/
theorem ex81_father :
    (RifFrag.closure [classMembershipRule] 2 (removeUsedWithProfile g81)).filter
      (fun t => t.p == .iri (ex "isFatherOf")) = [iriT (ex "Uwe") (ex "isFatherOf") (ex "Adrian")] := by
  decide

open RifFrag in
/-- §8.3 rule (built-ins `pred:dateTime-greater-than`, `pred:dateTime-less-than`
  recorded, not evaluated, i.e. treated as true). -/
def hospitalRule : Rule :=
  { head := ⟨.var "EVT", .const (.iri (ex "hasHospitalization")), .var "HOSP"⟩,
    body := [⟨.var "HOSP", .const (.iri (rdf "type")), .const (.iri (ex "HospitalEncounter"))⟩,
             ⟨.var "HOSP", .const (.iri (ex "startsNoEarlierThan")), .var "ENCOUNTER_START"⟩,
             ⟨.var "HOSP", .const (.iri (ex "stopsNoLaterThan")), .var "ENCOUNTER_STOP"⟩,
             ⟨.var "EVT", .const (.iri (rdf "type")), .const (.iri (ex "HealthCareEvent"))⟩,
             ⟨.var "EVT", .const (.iri (ex "startsNoEarlierThan")), .var "EVT_START_MIN"⟩],
    builtins := ["pred:dateTime-greater-than", "pred:dateTime-less-than"] }

def dt (s : String) : Term := .lit (.typed s (xsd "dateTime"))

/-- §8.3 data (2)–(10) (statement (1), the rif:usedWithProfile triple, removed). -/
def g83 : Graph :=
  [ iriT (ex "Operation1") (rdf "type") (ex "HealthCareEvent"),
    ⟨.iri (ex "Operation1"), .iri (ex "startsNoEarlierThan"), dt "2000-12-01T05:00:00"⟩,
    ⟨.iri (ex "Operation1"), .iri (ex "startsNoEarlierThan"), dt "2000-12-11T16:31:00"⟩,
    iriT (ex "Episode1") (rdf "type") (ex "HospitalEncounter"),
    ⟨.iri (ex "Episode1"), .iri (ex "startsNoEarlierThan"), dt "2000-11-31T12:00:00"⟩,
    ⟨.iri (ex "Episode1"), .iri (ex "stopsNoEarlierThan"), dt "2000-12-26T05:36:00"⟩,
    iriT (ex "XRay1") (rdf "type") (ex "HealthCareEvent"),
    ⟨.iri (ex "XRay1"), .iri (ex "startsNoEarlierThan"), dt "1960-01-10T03:00:00"⟩,
    ⟨.iri (ex "XRay1"), .iri (ex "stopsNoEarlierThan"), dt "1960-01-11T07:00:00"⟩ ]

/-- §8.3 claims the binding (ex:Operation1, ex:Episode1).  The rule body asks
  for `ex:stopsNoLaterThan` but the data only has `ex:stopsNoEarlierThan`, so
  even with the built-ins treated as true no ex:hasHospitalization triple is
  derived: the least model has none (see Observations). -/
theorem ex83_no_hospitalization :
    (RifFrag.closure [hospitalRule] 3 g83).all (fun t => t.p != .iri (ex "hasHospitalization")) = true := by
  decide

/-- The same rule over data with `ex:stopsNoLaterThan` would give the stated answer. -/
theorem ex83_with_stopsNoLaterThan :
    let g := g83.map fun t => if t.p = .iri (ex "stopsNoEarlierThan") then
      { t with p := .iri (ex "stopsNoLaterThan") } else t
    ⟨.iri (ex "Operation1"), .iri (ex "hasHospitalization"), .iri (ex "Episode1")⟩ ∈
      RifFrag.closure [hospitalRule] 1 g := by
  decide

/-- §8.4.2.2 default graph. -/
def g8422 : Graph :=
  [ ⟨.iri "http://www.example.org/bob", .iri "http://purl.org/vocab/relationship/worksWith",
      .iri "http://www.example.org/alice"⟩,
    iriT "http://example.org/r1" rifUsedWithProfile simpleProfile ]

open RifFrag in
/-- §8.4.2.2 rule `?S[foaf:knows -> ?O] :- ?S[rel:worksWith -> ?O]`. -/
def knowsRule : Rule :=
  { head := ⟨.var "S", .const (.iri "http://xmlns.com/foaf/0.1/knows"), .var "O"⟩,
    body := [⟨.var "S", .const (.iri "http://purl.org/vocab/relationship/worksWith"), .var "O"⟩] }

/-- §8.4.2.2 "the SPARQL query SELECT * WHERE { ?S ?P ?O } returns :bob
  foaf:knows :alice / :bob rel:worksWith :alice": the least model of the
  combination (scoping graph without the rif:usedWithProfile statement). -/
theorem ex8422_answers :
    treatAsRuleset g8422 = [.doc "http://example.org/r1", .graph (g8422.take 1) simpleProfile] ∧
    RifFrag.closure [knowsRule] 2 (removeUsedWithProfile g8422) =
      [ ⟨.iri "http://www.example.org/bob", .iri "http://purl.org/vocab/relationship/worksWith",
          .iri "http://www.example.org/alice"⟩,
        ⟨.iri "http://www.example.org/bob", .iri "http://xmlns.com/foaf/0.1/knows",
          .iri "http://www.example.org/alice"⟩ ] := by
  decide

/-! ## §9 Data sets -/

def graphA : Graph := [iriT (ex "p") (rdfs "domain") (ex "A")]
def graphB : Graph := [iriT (ex "x") (ex "p") (ex "y")]

/-- §9 "SELECT ?inst FROM <a.rdf> FROM <b.rdf> WHERE { ?inst rdf:type ex:A }
  has the answer { (inst, ex:x) }" (for every RDFS entailment relation; rdfs2). -/
theorem ex9_from_merge (E : RDFSEntailment) :
    (rdfsRegime E).solution (fromMerge [graphA, graphB]) [tpVar "inst" (rdf "type") (ex "A")]
      (mkSol [("inst", .iri (ex "x"))]) :=
  solution_of_ground _ _ _ _ _ [iriT (ex "x") (rdf "type") (ex "A")]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (E.rdfs2 _ (ex "p") (.iri (ex "A")) (.iri (ex "x")) (.iri (ex "y")) (by decide) (by decide))
    (c2Vocab_of_check _ _ _ _ (by decide))

/-- §9 under simple entailment neither named graph alone yields a binding (the
  RDFS claim of emptiness is not provable from the abstract parameters). -/
theorem ex9_named_graphs_simple (c2 : C2Cond) (g : IRI) (μ : SolMap) :
    ¬ GraphVarSolution (RegimeSolution simpleRelation c2)
      ⟨[], [("http://example.org/a.rdf", graphA), ("http://example.org/b.rdf", graphB)]⟩
      [tpVar "inst" (rdf "type") (ex "A")] g μ := by
  intro ⟨G, hG, sk, hsk, σ, hd, _, hc1, _⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((hd "inst").mpr (by decide))
  obtain ⟨G', hi, hm⟩ := simple_C1_mem hc1
  have hG' := instGraph_tpVar μ σ _ _ _ t G' ht hi
  subst hG'
  have hmem := hm _ (List.mem_singleton_self _)
  have hA : graphA.sk sk = graphA := by simp [graphA, Graph.sk, Triple.sk, Term.sk, iriT]
  have hB : graphB.sk sk = graphB := by simp [graphB, Graph.sk, Triple.sk, Term.sk, iriT]
  have keyA : ∀ tr ∈ graphA, tr.p ≠ .iri (rdf "type") := by decide
  have keyB : ∀ tr ∈ graphB, tr.p ≠ .iri (rdf "type") := by decide
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hG
  rcases hG with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [hA] at hmem; exact keyA _ hmem rfl
  · rw [hB] at hmem; exact keyB _ hmem rfl

/-! ## §10 Property paths (informative) -/

/-- §10 data. -/
def g10 : Graph :=
  [ iriT (ex "a") (rdf "type") (ex "C"), iriT (ex "C") (rdfs "subClassOf") (ex "D"),
    iriT (ex "a") (ex "p1") (ex "b"), iriT (ex "b") (ex "p2") (ex "c"),
    iriT (ex "p2") (rdfs "subPropertyOf") (ex "p3") ]

/-- §10 the table for `Path(?x, ZeroOrMorePath(link(rdfs:subClassOf)), ?type)`
  lists the zero-length pairs for ex:a, ex:b, ex:c, ex:C, ex:D only; ex:p2 and
  ex:p3 are also nodes (subject/object) of the graph (see Observations). -/
theorem ex10_nodes :
    g10.nodes = [.iri (ex "a"), .iri (ex "C"), .iri (ex "D"), .iri (ex "b"), .iri (ex "c"),
      .iri (ex "p2"), .iri (ex "p3")] := by decide

/-! ## Appendix C: the four conditions -/

/-- Appendix C, condition 1: "All entailment regimes use the same definition of
  scoping graph as simple entailment ... Thus, E-equivalence to AG up to RDF
  graph equivalence is immediate."  Proved for every entailment relation with
  the assumed properties. -/
theorem condition1_holds (E : EntailmentRelation) : Condition1 E := by
  intro AG ds B SG SG' _ h1 h2
  refine ⟨h1.1.symm.trans h2.1, ?_, ?_⟩
  · exact E.equiv_left _ _ _ h1.1 (E.subgraph AG AG (fun _ h => h))
  · exact E.equiv_left _ _ _ h1.1.symm (E.subgraph SG SG (fun _ h => h))

/-- Appendix C, condition 2: "BGPs that can only be instantiated into malformed
  triples ... do not have a valid pattern instance mapping and the condition is
  satisfied" — every pattern instance mapping admitted by an RDF-style regime
  yields well-formed triples. -/
theorem condition2_holds (E : EntailmentRelation) (c2 : C2Cond) (sk : SkolemMap) :
    Condition2 (fun G => G.wellFormed = true) (fun SG B μ σ => Qualifies E c2 sk SG B μ σ) := by
  intro SG B μ σ ⟨_, ⟨_, G', hi, hwf, _⟩, _, _⟩
  exact ⟨G', hi, hwf⟩

/-- Appendix C, condition 4, for the RDF-Based regime: bindings lie in
  terms(SG) ∪ owl2V-Minus ∪ Lit(SG). -/
theorem bindings_finite_lit {Val} (C : CanonicalSetup Val) (E : EntailmentRelation) (V : List IRI) :
    BindingsFinite (RegimeSolution E (C2Lit C V)) := by
  intro SG B
  refine ⟨SG.terms ++ V.map Term.iri ++ (LitSG C SG).map Term.lit,
    fun μ ⟨_, _, σ, hd, _, _, hc2⟩ v t hv => ?_⟩
  have hvB : v ∈ B.vars := (hd v).mp (by simp [hv])
  have h2 := hc2 v hvB t hv
  cases t with
  | lit l => exact List.mem_append_right _ (List.mem_map_of_mem h2)
  | iri i =>
    rcases h2 with h | ⟨j, hj, hm⟩
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · cases hj; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm))
  | bnode b =>
    rcases h2 with h | ⟨j, hj, _⟩
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · cases hj

/-! ### Earlier finding SE-2 reproduced: multiplicities can be unbounded -/

/-- `SELECT * WHERE { [] rdf:type rdf:Property }` -/
def bgpAnonProp : BGP := [⟨.term (.bnode "b"), .term (.iri (rdf "type")), .term (.iri (rdf "Property"))⟩]

def sigmaN (k : Nat) : InstMap := fun b => if b = "b" then some (.iri (rdfMember (k + 1))) else none

theorem sigmaN_injective {j k : Nat} (h : sigmaN j = sigmaN k) : j = k := by
  have := congrFun h "b"
  simp [sigmaN] at this
  have := rdfMember_injective this
  omega

theorem sigmaN_qualifies (E : RDFEntailment) (sk : SkolemMap) (k : Nat) :
    Qualifies E.toEntailmentRelation (C2Vocab rdfVMinus) sk [] bgpAnonProp (mkSol []) (sigmaN k) := by
  have hdom : InstDomEq (sigmaN k) bgpAnonProp.bnodes := by
    intro b
    show (sigmaN k b).isSome ↔ b ∈ ["b"]
    by_cases h : b = "b" <;> simp [sigmaN, h]
  have hi : InstGraph (mkSol []) (sigmaN k) bgpAnonProp [typeT (.iri (rdfMember (k + 1))) (rdf "Property")] := rfl
  have hax := E.axiomatic [] (typeT (.iri (rdfMember (k + 1))) (rdf "Property")) (Or.inr (Or.inl ⟨k + 1, by omega, rfl⟩))
  exact ⟨domEq_mkSol [] _ rfl, ⟨hdom, _, hi, rfl, hax⟩, ⟨_, hi, rfl, hax⟩,
    fun x hx => by cases hx⟩

/-- SE-2 (earlier audit), reproduced: under the RDF regime, over the empty graph,
  the empty solution of `[] rdf:type rdf:Property` has no multiplicity ("the
  maximal number of distinct RDF instance mappings σ" does not exist), for every
  RDF entailment relation and every Skolem function. -/
theorem SE2_no_multiplicity (E : RDFEntailment) (sk : SkolemMap) (n : Nat) :
    ¬ Multiplicity E.toEntailmentRelation (C2Vocab rdfVMinus) sk [] bgpAnonProp (mkSol []) n := by
  intro ⟨_, hmax⟩
  have hnd : ((List.range (n + 1)).map sigmaN).Nodup :=
    List.Pairwise.map sigmaN (fun _ _ hab h => hab (sigmaN_injective h)) List.nodup_range
  have := hmax _ hnd (fun σ hσ => by
    simp only [List.mem_map] at hσ
    obtain ⟨k, _, rfl⟩ := hσ
    exact sigmaN_qualifies E sk k)
  simp at this
  omega

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
