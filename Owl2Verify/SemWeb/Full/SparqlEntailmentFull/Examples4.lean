import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples3

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples4

  Completion-pass validation (December 2026), part 2:
  * Appendix B with the full parser `OwlParse`: the examples of §§6.1, 6.4.5,
    7.1, 7.1.3, 7.3.2, 7.4;
  * §8.1 with the Horn-rule RIF background: the solution and its uniqueness;
  * §8.4.2.2 the varname query against the RIF-in-RDF encoding;
  * §10 / §10.1 property-path evaluation; §9 merge.
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull
open OwlParse

def tpI (s p o : IRI) : TriplePattern := ⟨.term (.iri s), .term (.iri p), .term (.iri o)⟩
def ptB (b : BNode) : PTerm := .term (.bnode b)
def ptI (i : IRI) : PTerm := .term (.iri i)

/-! ## §7.1: triples and functional-style axioms -/

/-- §7.1 "the triples ex:Peter rdf:type _:x . _:x rdf:type owl:Restriction ;
  owl:onProperty ex:hasFather ; owl:someValuesFrom ex:Person ." -/
def bgp71 : BGP :=
  [ ⟨ptI (ex "Peter"), ptI (rdf "type"), ptB "x"⟩, ⟨ptB "x", ptI (rdf "type"), ptI (owl "Restriction")⟩,
    ⟨ptB "x", ptI (owl "onProperty"), ptI (ex "hasFather")⟩,
    ⟨ptB "x", ptI (owl "someValuesFrom"), ptI (ex "Person")⟩ ]

def decls71 : List (EntityType × IRI) :=
  [(.objectProperty, ex "hasFather"), (.class_, ex "Person"), (.objectProperty, ex "hasBrother")]

/-- "corresponds to FSS syntax axiom ClassAssertion(ObjectSomeValuesFrom(ex:hasFather
  ex:Person) ex:Peter)" (declarations from O(SG); the auxiliary blank node _:x
  is not part of the axiom). -/
theorem ex71_restriction :
    parseBGP "o" decls71 bgp71 =
      some [.classAssertion (.objSome (.prop (.iri (ex "hasFather"))) (.cls (.iri (ex "Person"))))
        (.named (ex "Peter"))] := rfl

/-- "ex:Peter ex:hasBrother _:y . corresponds to the FSS axiom
  ObjectPropertyAssertion(ex:hasBrother ex:Peter _:y)" (_:y an anonymous individual). -/
theorem ex71_anonymous :
    parseBGP "o" decls71 [⟨ptI (ex "Peter"), ptI (ex "hasBrother"), ptB "y"⟩] =
      some [.objectPropertyAssertion (.prop (.iri (ex "hasBrother"))) (.named (ex "Peter")) (.anonymous "y")] :=
  rfl

/-- Without the declaration of ex:hasFather the restriction cannot be
  disambiguated ("It MUST be possible to disambiguate all IRIs and variables"). -/
theorem ex71_needs_declaration : parseBGP "o" [(.class_, ex "Person")] bgp71 = none := rfl

/-! ## §7.1.3 variable typing with the full parser -/

/-- "?x ex:p ?y" with ex:p a data property parses to DataPropertyAssertion with
  ?x an individual variable and ?y a literal variable. -/
theorem ex713_data_property :
    parseBGP "o" [(.dataProperty, ex "p")] [⟨.var "x", ptI (ex "p"), .var "y"⟩] =
      some [.dataPropertyAssertion (.iri (ex "p")) (.var "x") (.var "y")] := rfl

/-- `?s ?p ?o` is not legal: ?p is not declared, so no row of Table 16 applies. -/
theorem ex713_spo_not_parsed : parseBGP "o" [] [⟨.var "s", .var "p", .var "o"⟩] = none := rfl

/-- A class variable declared in the BGP ("?x rdf:type owl:Class"). -/
theorem ex713_class_vars :
    parseBGP "o" [] [⟨.var "x", ptI (rdf "type"), ptI (owl "Class")⟩, ⟨.var "y", ptI (rdf "type"), ptI (owl "Class")⟩,
      ⟨.var "x", ptI (rdfs "subClassOf"), .var "y"⟩] =
      some [.declaration .class_ (.var "x"), .declaration .class_ (.var "y"),
        .subClassOf (.cls (.var "x")) (.cls (.var "y"))] := rfl

/-- §7.4 "one can use the BGP ?x rdfs:subClassOf ?y to query for pairs of sub
  and superclasses": taken literally (without the typing triples of the
  previous theorem) the BGP is not legal, since CE(?x) is only defined for
  declared class variables (Appendix B.1).  See Observations (O20). -/
theorem ex74_subclass_needs_typing :
    parseBGP "o" [] [⟨.var "x", ptI (rdfs "subClassOf"), .var "y"⟩] = none := rfl

/-- §7.4 the higher-order query: a variable in the position of a quantifier
  (`?x ex:Person` inside the restriction) is not parsed. -/
theorem ex74_higher_order_not_parsed :
    parseBGP "o" decls71
      [ ⟨ptI (ex "Peter"), ptI (rdf "type"), ptB "r"⟩, ⟨ptB "r", ptI (rdf "type"), ptI (owl "Restriction")⟩,
        ⟨ptB "r", ptI (owl "onProperty"), ptI (ex "hasBrother")⟩, ⟨ptB "r", .var "x", ptI (ex "Person")⟩ ] = none := rfl

/-- CP 4: an undeclared variable used both as an individual and as a literal. -/
theorem exCP4_full_parser :
    parseBGP "o" [(.objectProperty, ex "op"), (.dataProperty, ex "dp")]
      [⟨ptI (ex "a"), ptI (ex "op"), .var "z"⟩, ⟨ptI (ex "a"), ptI (ex "dp"), .var "z"⟩] = none := rfl

/-! ## §6.1: the union class -/

/-- §6.1 "?x a [ rdf:type owl:Class ; owl:unionOf ( ex:C ex:D ) ]", list cells
  expanded as in §1.1.1. -/
def bgp61 : BGP :=
  (Graph.toBGP (expandCollection freshCells 0 [.iri (ex "C"), .iri (ex "D")]).2) ++
  [ ⟨.var "x", ptI (rdf "type"), ptB "u"⟩, ⟨ptB "u", ptI (rdf "type"), ptI (owl "Class")⟩,
    ⟨ptB "u", ptI (owl "unionOf"), ptB "l0"⟩ ]

/-- Under the Direct regime the BGP is ClassAssertion(ObjectUnionOf(ex:C ex:D) ?x). -/
theorem ex61_union_parse :
    parseBGP "o" [(.class_, ex "C"), (.class_, ex "D")] bgp61 =
      some [.classAssertion (.unionOf [.cls (.iri (ex "C")), .cls (.iri (ex "D"))]) (.var "x")] := rfl

/-- "ex:E owl:unionOf ( ex:C ex:D )" with ex:E a class: Table 18,
  EquivalentClasses(ex:E ObjectUnionOf(ex:C ex:D)). -/
theorem ex61_table18 :
    ontologyOf [] ([⟨.bnode "o", .iri (rdf "type"), .iri (owl "Ontology")⟩,
      iriT (ex "C") (rdf "type") (owl "Class"), iriT (ex "D") (rdf "type") (owl "Class"),
      iriT (ex "E") (rdf "type") (owl "Class"), ⟨.iri (ex "E"), .iri (owl "unionOf"), .bnode "l0"⟩] ++
      (expandCollection freshCells 0 [.iri (ex "C"), .iri (ex "D")]).2) =
      some [.declaration .class_ (.iri (ex "C")), .declaration .class_ (.iri (ex "D")),
        .declaration .class_ (.iri (ex "E")),
        .equivalentClasses [.cls (.iri (ex "E")), .unionOf [.cls (.iri (ex "C")), .cls (.iri (ex "D"))]]] := rfl

/-! ## §6.4.5: the misspelt ontology header -/

/-- §6.4.5's graph uses `owl:ontology` (lower case): it has no ontology header,
  so O(G) is undefined (Table 4 "It MUST be possible to match exactly one such
  pattern"). -/
theorem ex645_no_ontology : ontologyOf [] g645 = none := rfl

/-- With the header spelt `owl:Ontology` the graph maps to the two class
  declarations and the two subclass axioms. -/
theorem ex645_corrected :
    ontologyOf [] (g645.map fun t => if t.o = .iri (owl "ontology") then { t with o := .iri (owl "Ontology") } else t) =
      some [.declaration .class_ (.iri (ex "C")), .declaration .class_ (.iri (ex "D")),
        .subClassOf (.cls (.iri (ex "C"))) (.cls (.iri (ex "D"))),
        .subClassOf (.cls (.iri (ex "D"))) (.cls (.iri (ex "C")))] := rfl

/-! ## §7.3.2: the data-range example -/

/-- "an ontology with a data property ex:dp": header and declaration added. -/
def g732Onto : Graph :=
  ⟨.bnode "o", .iri (rdf "type"), .iri (owl "Ontology")⟩ ::
    iriT (ex "dp") (rdf "type") (owl "DatatypeProperty") :: g732Mary

def dr732 : DRx :=
  .restriction (.iri (xsd "int"))
    [(xsd "minExclusive", .typedLiteral "5" (xsd "int")), (xsd "maxExclusive", .typedLiteral "8" (xsd "int"))]

/-- The Turtle of §7.3.2 maps to "ClassAssertion(DataExactCardinality(2 ex:dp
  DatatypeRestriction(xsd:int xsd:minExclusive "5"^^xsd:int xsd:maxExclusive
  "8"^^xsd:int)) ex:Peter)", and Mary's triple to DataPropertyAssertion. -/
theorem ex732_ontology :
    ontologyOf [] g732Onto =
      some [.declaration .dataProperty (.iri (ex "dp")),
        .classAssertion (.dataCard .exact 2 (.iri (ex "dp")) (some dr732)) (.named (ex "Peter")),
        .dataPropertyAssertion (.iri (ex "dp")) (.named (ex "Mary")) (.typedLiteral "6" (xsd "int"))] := rfl

/-- "SELECT ?s ?d WHERE { ?s ex:dp ?d } where the BGP is mapped to the
  following FSS element: DataPropertyAssertion(ex:dp ?s ?d)" — with AllDecl
  taken from the queried graph (CP 2). -/
theorem ex732_query :
    parseBGP "q" (declsOfGraph [] g732Onto) [⟨.var "s", ptI (ex "dp"), .var "d"⟩] =
      some [.dataPropertyAssertion (.iri (ex "dp")) (.var "s") (.var "d")] := rfl

/-! ## The concrete Direct background on §7.3.2 -/

section
variable (ent : List AxiomX → AxiomX → Prop) (cons isDL : List AxiomX → Prop)

/-- In `parsedBackground`, O(G) and OE are the parsers. -/
theorem ex732_background_O :
    (parsedBackground "q" (fun _ => []) ent cons isDL).O g732Onto = ontologyOf [] g732Onto := rfl

end

/-! ## §8.1 with the Horn-rule RIF background -/

def rif81 : RifBackground := hornRifBackground [("Class_Membership_rule.rifps", [classMembershipRule])]
def bgp81 : BGP := [⟨.var "father", ptI (ex "isFatherOf"), .var "child"⟩]

theorem rif81_doc : rif81.referencedDoc g81 = some [classMembershipRule] := rfl

/-- §8.1 Legal Graphs: the graph refers to a safe document without imports. -/
theorem ex81_legal : rif81.legalGraph g81 := by
  refine ⟨by decide, by decide, [classMembershipRule], rif81_doc, ⟨by decide, ?_⟩, id, ?_⟩
  · intro r hr; simp at hr; subst hr; rfl
  · intro p hp; simp [rif81, hornRifBackground] at hp

theorem Graph.sk_ground (sk : SkolemMap) : ∀ G : Graph, G.ground = true → G.sk sk = G
  | [], _ => rfl
  | ⟨s, p, o⟩ :: G, h => by
    simp only [Graph.ground, List.all_cons, Bool.and_eq_true] at h
    have ih := Graph.sk_ground sk G h.2
    simp only [Graph.sk, List.map_cons] at *
    rw [ih]
    have h1 := h.1
    simp only [Triple.ground, Bool.and_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1
    cases s <;> cases p <;> cases o <;> simp_all [Triple.sk, Term.sk, Term.isBNode]

/-- §8.1 "producing the single solution ex:Uwe ex:isFatherOf ex:Adrian": the
  solution exists under the regime of `rif81`. -/
theorem ex81_solution (sk : SkolemMap) :
    rif81.Solution [classMembershipRule] sk g81 bgp81
      (mkSol [("father", .iri (ex "Uwe")), ("child", .iri (ex "Adrian"))]) := by
  refine ⟨InstMap.empty, domEq_mkSol _ _ (by decide), by
    rw [show bgp81.bnodes = [] by decide]; exact instDomEq_empty_nil,
    [iriT (ex "Uwe") (ex "isFatherOf") (ex "Adrian")], by decide, ?_, ?_, ?_⟩
  · rw [Graph.sk_ground sk _ (by decide)]; decide
  · rw [Graph.sk_ground sk _ (by decide)]; decide
  · rw [Graph.sk_ground sk _ (by decide), Graph.sk_ground sk _ (by decide)]
    exact ⟨2, fun b => .bnode b, fun t ht => by
      simp at ht; subst ht; decide⟩

/-- The closure of g81 is reached after two rounds. -/
theorem ex81_fixpoint :
    RifFrag.step [classMembershipRule] (RifFrag.closure [classMembershipRule] 2 g81) =
      RifFrag.closure [classMembershipRule] 2 g81 := by decide

/-- ... and contains exactly one ex:isFatherOf triple. -/
theorem ex81_closure_father :
    ∀ t ∈ RifFrag.closure [classMembershipRule] 2 g81, t.p = .iri (ex "isFatherOf") →
      t = iriT (ex "Uwe") (ex "isFatherOf") (ex "Adrian") := by decide

/-- §8.1 uniqueness: every solution binds father to ex:Uwe and child to ex:Adrian. -/
theorem ex81_unique (sk : SkolemMap) (μ : SolMap) (hsk : IsSkolemization sk g81 bgp81)
    (h : rif81.Solution [classMembershipRule] sk g81 bgp81 μ) :
    μ "father" = some (.iri (ex "Uwe")) ∧ μ "child" = some (.iri (ex "Adrian")) := by
  obtain ⟨σ, hd, _, G', hi, hg, _, he⟩ := h
  obtain ⟨tf, htf⟩ := Option.isSome_iff_exists.mp ((hd "father").mpr (by decide))
  obtain ⟨tc, htc⟩ := Option.isSome_iff_exists.mp ((hd "child").mpr (by decide))
  have hG : G' = [⟨tf, .iri (ex "isFatherOf"), tc⟩] := by
    simp [InstGraph, applyP, applyTP, applyPT, bgp81, htf, htc, BGP.toGraph?, ptI,
      TriplePattern.toTriple?, PTerm.toTerm?, List.mapM, List.mapM.loop] at hi
    exact hi.symm
  subst hG
  rw [Graph.sk_ground sk g81 (by decide)] at he
  obtain ⟨n, he⟩ := he
  have hm := (simpleEntails_ground_iff _ _ hg).mp he _ (List.mem_cons_self ..)
  have h2 := RifFrag.closure_sub_two _ _ ex81_fixpoint n _ hm
  have h3 := ex81_closure_father _ h2 (by simp [Triple.sk, Term.sk])
  simp only [iriT, Triple.sk, Triple.mk.injEq] at h3
  obtain ⟨h4, -, h5⟩ := h3
  refine ⟨?_, ?_⟩
  · rw [htf]
    cases tf with
    | iri i => simp [Term.sk] at h4; rw [h4]
    | lit l => simp [Term.sk] at h4
    | bnode b =>
      exfalso
      cases hb : sk b with
      | none => simp [Term.sk, hb] at h4
      | some k =>
        have := (hsk.1 b).mp (by rw [hb]; rfl)
        rw [show g81.bnodes = [] by decide] at this
        exact absurd this List.not_mem_nil
  · rw [htc]
    cases tc with
    | iri i => simp [Term.sk] at h5; rw [h5]
    | lit l => simp [Term.sk] at h5
    | bnode b =>
      exfalso
      cases hb : sk b with
      | none => simp [Term.sk, hb] at h5
      | some k =>
        have := (hsk.1 b).mp (by rw [hb]; rfl)
        rw [show g81.bnodes = [] by decide] at this
        exact absurd this List.not_mem_nil

/-! ## §8.4.2.2 the query on variable names -/

def rifNS2007 : String := "http://www.w3.org/2007/rif#"

/-- The `:Var` nodes of the RIF-in-RDF encoding of r1 printed in §8.4.2.2 (two in
  the `:if` frame, two in the `:then` frame, two in `:vars`), with `:` =
  `http://www.w3.org/2007/rif#`. -/
def r1VarNodes : Graph :=
  (["S", "O", "S", "O", "S", "O"].zipIdx).flatMap fun (n, i) =>
    [ ⟨.bnode ("v" ++ toString i), .iri (rdf "type"), .iri (rifNS2007 ++ "Var")⟩,
      ⟨.bnode ("v" ++ toString i), .iri (rifNS2007 ++ "varname"), .lit (.plain n)⟩ ]

/-- `SELECT DISTINCT ?N WHERE { GRAPH <r1> { [ P ?N ] } }` by subgraph matching
  (simple entailment; the blank node `[ ]` matches any subject). -/
def varnameAnswers (G : Graph) (P : IRI) : List Term :=
  (G.filterMap fun t => if t.p = .iri P then some t.o else none).eraseDups

/-- With the prefix printed in §8.4.2.2 (`PREFIX rif: <http://www.example.org/>`)
  the query asks for `<http://www.example.org/varname>`, which the encoding does
  not use: the answer is empty, not "S", "O".  With the RIF namespace it is the
  printed table.  See Observations (O19). -/
theorem ex8422_varname :
    varnameAnswers r1VarNodes "http://www.example.org/varname" = [] ∧
    varnameAnswers r1VarNodes (rifNS2007 ++ "varname") = [.lit (.plain "S"), .lit (.plain "O")] := by
  decide

/-! ## §10 property paths -/

/-- §10 "evaluating Path(?x, ZeroOrMorePath(link(rdfs:subClassOf)), ?type)
  yields" the five reflexive pairs for ex:a, ex:b, ex:c, ex:C, ex:D and (ex:C,
  ex:D); evaluation by the SPARQL 1.1 Query semantics also contains (ex:p2,
  ex:p2) and (ex:p3, ex:p3), since ex:p2 and ex:p3 are nodes of the graph
  (review NSUE-22 / O12). -/
theorem ex10_zeroOrMore :
    evalPath g10 (.zeroOrMore (.link (rdfs "subClassOf"))) =
      [(.iri (ex "a"), .iri (ex "a")), (.iri (ex "C"), .iri (ex "C")), (.iri (ex "D"), .iri (ex "D")),
       (.iri (ex "b"), .iri (ex "b")), (.iri (ex "c"), .iri (ex "c")), (.iri (ex "p2"), .iri (ex "p2")),
       (.iri (ex "p3"), .iri (ex "p3")), (.iri (ex "C"), .iri (ex "D"))] := by decide

/-- §10 "Evaluating Bgp(ex:a ex:p1 ?tmp1 . ?tmp1 ex:p3 ?c) would yield an empty
  solution set under simple entailment". -/
theorem ex10_seq_simple_empty : evalPath g10 (.seq (.link (ex "p1")) (.link (ex "p3"))) = [] := by decide

/-- §10 "Under RDFS entailment we get, however, tmp1 = ex:b, c = ex:c": the RDFS
  consequence ex:b ex:p3 ex:c (rdfs7) completes the BGP. -/
theorem ex10_rdfs_tmp1 (E : RDFSEntailment) :
    E.entails g10 [iriT (ex "a") (ex "p1") (ex "b"), iriT (ex "b") (ex "p3") (ex "c")] := by
  have h7 : E.entails g10 [iriT (ex "b") (ex "p3") (ex "c")] :=
    E.rdfs7 g10 (ex "p2") (ex "p3") _ _ (by decide) (by decide)
  exact E.cut _ _ (iriT (ex "b") (ex "p3") (ex "c")) (by decide) h7
    (E.subgraph _ _ (by decide))

/-- §10.1 "SELECT * WHERE { ?s (ex:p3+) ?o } over the above given example data,
  the result is empty". -/
theorem ex101_oneOrMore_empty : evalPath g10 (.oneOrMore (.link (ex "p3"))) = [] := by decide

/-- §10 final table: projecting the join onto (type, c) gives (C, c), (D, c),
  (D, c) — (D, c) twice. -/
theorem ex10_final_projection :
    let join := ([(Term.iri (ex "C"), Term.iri (ex "C")), (.iri (ex "D"), .iri (ex "D")),
      (.iri (ex "C"), .iri (ex "D"))]).map fun p => (p.2, Term.iri (ex "c"))
    join = [(.iri (ex "C"), .iri (ex "c")), (.iri (ex "D"), .iri (ex "c")), (.iri (ex "D"), .iri (ex "c"))] := by
  decide

/-! ## §9 FROM merge -/

/-- §9 graphs a.rdf and b.rdf are ground, so their union is a merge. -/
theorem ex9_union_is_merge : IsMerge (fromMerge [graphA, graphB]) [graphA, graphB] :=
  union_isMerge_of_ground _ (by decide)

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
