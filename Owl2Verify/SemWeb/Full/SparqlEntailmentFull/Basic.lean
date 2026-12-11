/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Basic

  SPARQL 1.1 Entailment Regimes (W3C Recommendation 21 March 2013),
  https://www.w3.org/TR/sparql11-entailment/ — Section 1 (Introduction):
  document conventions (1.1.1–1.1.4), the general conditions on extensions of
  basic graph pattern matching (1.3) and the parts of an entailment regime (1.4).

  Modelling conventions (whole module):
  * IRIs, blank-node labels and variable names are `String`s.  Finite sets of
    the specification (graphs, BGPs, vocabularies) are `List`s read as sets
    (membership is what counts; duplicates and order are irrelevant).
  * Partial maps (solution mappings μ, RDF instance mappings σ, Skolem
    functions sk) are functions into `Option`; `dom f` is where `f` is `some`.
  * Triples are *generalised* triples (any term in any position), so that the
    spec's requirement "P(BGP) are well-formed RDF triples" can be stated as a
    separate condition (`Triple.WellFormed`).
  * The entailment relations of the underlying semantics (RDF, RDFS, D, OWL 2,
    RIF) are not re-defined here: they are PARAMETERS (`EntailmentRelation` and
    the extensions in `Regimes.lean`), with the properties this document
    assumes of them as fields.  `simpleEntailment` is a concrete instance.
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull

/-! ## 1.1.2 Namespaces -/

/-- §1.1.3 "The term I denotes the set of all IRIs". -/
abbrev IRI := String
/-- §1.1.3 "RDF-B the set of all blank nodes in RDF graphs" (blank nodes are
  identified by a label; the label is not a name, cf. §1.1.1). -/
abbrev BNode := String
/-- §1.1.3 "The set of query variables is denoted as V and V is assumed to be
  countable, infinite, and disjoint from RDF-T." (`String` is countable and
  infinite; disjointness is by the separate constructor `PTerm.var`). -/
abbrev Var := String

/-- §1.1.2 table: prefix `rdf:` = `<http://www.w3.org/1999/02/22-rdf-syntax-ns#>`. -/
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
/-- §1.1.2 table: prefix `rdfs:` = `<http://www.w3.org/2000/01/rdf-schema#>`. -/
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"
/-- §1.1.2 table: prefix `owl:` = `<http://www.w3.org/2002/07/owl#>`. -/
def owlNS : String := "http://www.w3.org/2002/07/owl#"
/-- §1.1.2 table: prefix `xsd:` = `<http://www.w3.org/2001/XMLSchema#>`. -/
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
/-- §1.1.2 table: prefix `rif:` = `<www.w3.org/2007/rif#>` — transcribed
  verbatim; note this is a relative IRI reference (no scheme).  §8.4.2.2 uses
  `http://www.w3.org/2007/rif#` instead (see Observations, `rifNS_table_is_relative`). -/
def rifNSTable : String := "www.w3.org/2007/rif#"
/-- The `rif:` namespace as used in §8.4.2.2 (`@prefix rif: <http://www.w3.org/2007/rif#>`). -/
def rifNS : String := "http://www.w3.org/2007/rif#"
/-- §1.1.2 "the prefix ex: ... is assumed to be bound to an exemplary IRI such
  as <http://www.example.org/>". -/
def exNS : String := "http://www.example.org/"

def rdf (l : String) : IRI := rdfNS ++ l
def rdfs (l : String) : IRI := rdfsNS ++ l
def owl (l : String) : IRI := owlNS ++ l
def xsd (l : String) : IRI := xsdNS ++ l
def ex (l : String) : IRI := exNS ++ l

/-- Theorem form of the observation that the `rif:` binding in the §1.1.2 table
  differs from the one used in §8.4.2.2. -/
theorem rifNS_table_is_relative : rifNSTable ≠ rifNS ∧ ¬ ("http:".toList.isPrefixOf rifNSTable.toList) := by
  decide

/-! ### Decimal numerals for `rdf:_n`

  `rdf:_n` (n ∈ {1,2,…}) is written with the decimal numeral of `n`.  We use
  our own structurally recursive printer (`natDigits`) so that the kernel can
  evaluate it and so that injectivity can be proved (core Lean has no lemma that
  `Nat.repr` is injective).  `natDigits_eq_repr_examples` checks agreement with
  `toString` on samples. -/

/-- Decimal digit character of `d` (for `d < 10`). -/
def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

/-- Decimal digits of `n`, most significant first; `fuel ≥ n+1` suffices. -/
def natDigitsAux : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n => if n < 10 then [digitChar n] else natDigitsAux fuel (n / 10) ++ [digitChar (n % 10)]

/-- Decimal numeral of `n` as a character list. -/
def natDigits (n : Nat) : List Char := natDigitsAux (n + 1) n

/-- Value of a decimal digit character. -/
def charVal (c : Char) : Nat := c.toNat - 48

/-- Value of a decimal numeral (inverse of `natDigits`). -/
def ofDigits (l : List Char) : Nat := l.foldl (fun acc c => acc * 10 + charVal c) 0

theorem charVal_digitChar (d : Nat) (h : d < 10) : charVal (digitChar d) = d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem ofDigits_append_single (l : List Char) (c : Char) :
    ofDigits (l ++ [c]) = ofDigits l * 10 + charVal c := by
  simp [ofDigits, List.foldl_append]

theorem ofDigits_natDigitsAux : ∀ fuel n, n < fuel → ofDigits (natDigitsAux fuel n) = n
  | 0, n, h => absurd h (Nat.not_lt_zero n)
  | fuel + 1, n, h => by
    unfold natDigitsAux
    by_cases hn : n < 10
    · simp only [hn, ite_true]
      show ofDigits ([] ++ [digitChar n]) = n
      rw [ofDigits_append_single]
      simp [ofDigits, charVal_digitChar n hn]
    · simp only [hn, ite_false]
      rw [ofDigits_append_single, ofDigits_natDigitsAux fuel (n / 10) (by omega),
        charVal_digitChar _ (Nat.mod_lt _ (by decide))]
      omega

theorem ofDigits_natDigits (n : Nat) : ofDigits (natDigits n) = n :=
  ofDigits_natDigitsAux (n + 1) n (Nat.lt_succ_self n)

theorem natDigits_injective {n m : Nat} (h : natDigits n = natDigits m) : n = m := by
  rw [← ofDigits_natDigits n, ← ofDigits_natDigits m, h]

theorem natDigits_eq_repr_examples :
    natDigits 0 = (toString 0).toList ∧ natDigits 7 = (toString 7).toList ∧
    natDigits 10 = (toString 10).toList ∧ natDigits 2013 = (toString 2013).toList := by
  decide

/-- §2 "URI references of the form rdf:_n with n in {1, 2, ... }": the IRI `rdf:_n`. -/
def rdfMember (n : Nat) : IRI := rdfNS ++ String.ofList ('_' :: natDigits n)

theorem rdfMember_injective {n m : Nat} (h : rdfMember n = rdfMember m) : n = m := by
  have h2 := congrArg String.toList h
  simp only [rdfMember, String.toList_append, String.toList_ofList] at h2
  have h3 := List.append_cancel_left h2
  exact natDigits_injective (List.cons.inj h3).2

/-- The predicate "is of the form rdf:_n with n in {1, 2, ... }". -/
def IsRdfMember (i : IRI) : Prop := ∃ n, 1 ≤ n ∧ i = rdfMember n

/-- An IRI `rdf:l` whose local name does not start with `_` is not of the form `rdf:_n`. -/
theorem not_isRdfMember_of_head (l : String) (h : l.toList.head? ≠ some '_') :
    ¬ IsRdfMember (rdf l) := by
  intro ⟨n, _, hn⟩
  have h2 := congrArg String.toList hn
  simp only [rdf, rdfMember, String.toList_append, String.toList_ofList] at h2
  have h3 := List.append_cancel_left h2
  rw [h3] at h
  exact h rfl

/-! ## 1.1.3 Preliminary Definitions -/

/-- §1.1.3 "RDF-L the set of all RDF Literals" (RDF 2004 literals: plain
  literals with or without language tag, typed literals `"l"^^dt`). -/
inductive Literal where
  | plain (lex : String)
  | lang (lex : String) (tag : String)
  | typed (lex : String) (dt : IRI)
  deriving DecidableEq, Repr

/-- §1.1.3 "The set of RDF Terms, RDF-T, is I ∪ RDF-L ∪ RDF-B." -/
inductive Term where
  | iri (i : IRI)
  | lit (l : Literal)
  | bnode (b : BNode)
  deriving DecidableEq, Repr

def Term.isIRI : Term → Bool
  | .iri _ => true
  | _ => false
def Term.isLit : Term → Bool
  | .lit _ => true
  | _ => false
def Term.isBNode : Term → Bool
  | .bnode _ => true
  | _ => false

/-- (Generalised) triple: any RDF term in any position.  RDF triples are the
  well-formed ones (`Triple.WellFormed`). -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- RDF well-formedness (RDF Concepts 2004 §6.1, used in §1.3, §2, §3.3):
  subject an IRI or blank node, predicate an IRI, object any term.  "RDF
  forbids literals in the subject position" (§1.3). -/
def Triple.wellFormed (t : Triple) : Bool := !t.s.isLit && t.p.isIRI
abbrev Triple.WellFormed (t : Triple) : Prop := t.wellFormed = true

/-- A triple is ground if it contains no blank node. -/
def Triple.ground (t : Triple) : Bool := !t.s.isBNode && !t.p.isBNode && !t.o.isBNode

/-- An RDF graph: a finite set of triples (a `List` read as a set). -/
abbrev Graph := List Triple

def Graph.wellFormed (G : Graph) : Bool := G.all Triple.wellFormed
def Graph.ground (G : Graph) : Bool := G.all Triple.ground

/-- Terms occurring in a triple / graph ("μ(x) occurs in SG", §2 (C2)). -/
def Triple.terms (t : Triple) : List Term := [t.s, t.p, t.o]
def Graph.terms (G : Graph) : List Term := G.flatMap Triple.terms

/-- Blank nodes of a graph. -/
def Graph.bnodes (G : Graph) : List BNode :=
  G.terms.filterMap fun | .bnode b => some b | _ => none

/-- Names (IRIs and literals) of a graph: its vocabulary in the sense of
  RDF Semantics 2004 §1.3 ("the vocabulary of a graph is the set of names
  which occur ... in the graph"). -/
def Graph.vocab (G : Graph) : List Term := G.terms.filter fun t => !t.isBNode

/-- Elements that are either RDF terms or query variables (RDF-T ∪ V). -/
inductive PTerm where
  | term (t : Term)
  | var (v : Var)
  deriving DecidableEq, Repr

/-- §1.1.3 "A triple pattern is a member of the set:
  (RDF-T ∪ V) x (I ∪ V) x (RDF-T ∪ V)".  The predicate restriction is `TriplePattern.Legal`. -/
structure TriplePattern where
  s : PTerm
  p : PTerm
  o : PTerm
  deriving DecidableEq, Repr

/-- The predicate position of a triple pattern is in I ∪ V. -/
def TriplePattern.legal (tp : TriplePattern) : Bool :=
  match tp.p with
  | .var _ => true
  | .term (.iri _) => true
  | _ => false

/-- §1.1.3 "A basic graph pattern (BGP) is a set of triple patterns." -/
abbrev BGP := List TriplePattern

def TriplePattern.pterms (tp : TriplePattern) : List PTerm := [tp.s, tp.p, tp.o]
def BGP.pterms (B : BGP) : List PTerm := B.flatMap TriplePattern.pterms

/-- V(BGP), "the set of variables in BGP" (§2). -/
def BGP.vars (B : BGP) : List Var := B.pterms.filterMap fun | .var v => some v | _ => none
/-- B(BGP), "the set of blank nodes in BGP" (§2). -/
def BGP.bnodes (B : BGP) : List BNode :=
  B.pterms.filterMap fun | .term (.bnode b) => some b | _ => none
/-- IRIs and literals of a BGP (its vocabulary, for "a vocabulary disjoint from
  the vocabulary of SG and BGP", §2). -/
def BGP.vocab (B : BGP) : List Term :=
  B.pterms.filterMap fun | .term t => if t.isBNode then none else some t | _ => none

/-- Embedding of RDF triples / graphs as variable-free triple patterns. -/
def Triple.toPattern (t : Triple) : TriplePattern := ⟨.term t.s, .term t.p, .term t.o⟩
def Graph.toBGP (G : Graph) : BGP := G.map Triple.toPattern

/-- A solution mapping μ (SPARQL Query §18.1.8): a partial function from V to RDF-T. -/
abbrev SolMap := Var → Option Term
/-- An RDF instance mapping σ (SPARQL Query §18.1.6): a partial function from
  RDF-B to RDF-T. -/
abbrev InstMap := BNode → Option Term

/-- `dom(μ) = V(BGP)` (§2), with the variable set given as a list. -/
def DomEq (μ : SolMap) (vs : List Var) : Prop := ∀ v, (μ v).isSome ↔ v ∈ vs
/-- `dom(σ) = B(BGP)` (§2). -/
def InstDomEq (σ : InstMap) (bs : List BNode) : Prop := ∀ b, (σ b).isSome ↔ b ∈ bs

/-- The empty solution mapping (§3.4 "μ has an empty domain"). -/
def SolMap.empty : SolMap := fun _ => none
def InstMap.empty : InstMap := fun _ => none

/-- §1.1.3 "A pattern instance mapping P is the combination of an RDF instance
  mapping σ and solution mapping μ. ... P(x) = μ(σ(x))": blank nodes in the
  domain of σ are replaced by σ(b), variables in the domain of μ by μ(v). -/
def applyPT (μ : SolMap) (σ : InstMap) : PTerm → PTerm
  | .var v => match μ v with
    | some t => .term t
    | none => .var v
  | .term (.bnode b) => match σ b with
    | some t => .term t
    | none => .term (.bnode b)
  | .term t => .term t

def applyTP (μ : SolMap) (σ : InstMap) (tp : TriplePattern) : TriplePattern :=
  ⟨applyPT μ σ tp.s, applyPT μ σ tp.p, applyPT μ σ tp.o⟩

/-- `P(BGP)` for `P = (μ, σ)`. -/
def applyP (μ : SolMap) (σ : InstMap) (B : BGP) : BGP := B.map (applyTP μ σ)

/-- A variable-free triple pattern read as a (generalised) triple. -/
def PTerm.toTerm? : PTerm → Option Term
  | .term t => some t
  | .var _ => none
def TriplePattern.toTriple? (tp : TriplePattern) : Option Triple :=
  match tp.s.toTerm?, tp.p.toTerm?, tp.o.toTerm? with
  | some s, some p, some o => some ⟨s, p, o⟩
  | _, _, _ => none
/-- A variable-free BGP read as a set of (generalised) triples. -/
def BGP.toGraph? (B : BGP) : Option Graph := B.mapM TriplePattern.toTriple?

/-- "P(BGP) are well-formed RDF triples": `P(BGP)` is variable-free and every
  resulting triple is well-formed.  `G'` is the resulting RDF graph. -/
abbrev InstGraph (μ : SolMap) (σ : InstMap) (B : BGP) (G' : Graph) : Prop :=
  (applyP μ σ B).toGraph? = some G'

/-! ## 1.1.1 Graph syntax: equivalence of graphs up to blank-node renaming -/

/-- Rename blank nodes by `f`. -/
def Term.rename (f : BNode → BNode) : Term → Term
  | .bnode b => .bnode (f b)
  | t => t
def Triple.rename (f : BNode → BNode) (t : Triple) : Triple :=
  ⟨t.s.rename f, t.p.rename f, t.o.rename f⟩
def Graph.rename (f : BNode → BNode) (G : Graph) : Graph := G.map (Triple.rename f)

/-- Same set of triples. -/
def Graph.SetEq (G H : Graph) : Prop := ∀ t, t ∈ G ↔ t ∈ H

/-- §1.1.1 "the RDF graphs described by two Turtle documents which differ only
  by renaming their blank node identifiers will be understood to be
  equivalent": RDF graph equivalence (isomorphism) as a bijective blank-node
  renaming. -/
def Graph.Equivalent (G H : Graph) : Prop :=
  ∃ f g : BNode → BNode, (∀ b, g (f b) = b) ∧ (∀ b, f (g b) = b) ∧ Graph.SetEq (G.rename f) H

theorem Term.rename_id (t : Term) : t.rename id = t := by cases t <;> rfl

theorem Term.rename_comp (f g : BNode → BNode) (t : Term) :
    (t.rename f).rename g = t.rename (fun b => g (f b)) := by cases t <;> rfl

theorem Triple.rename_inv (f g : BNode → BNode) (hgf : ∀ b, g (f b) = b) (t : Triple) :
    (t.rename f).rename g = t := by
  cases t with
  | mk s p o =>
    simp only [Triple.rename, Term.rename_comp, hgf]
    show Triple.mk (s.rename id) (p.rename id) (o.rename id) = _
    simp [Term.rename_id]

/-- Graph equivalence is symmetric. -/
theorem Graph.Equivalent.symm {G H : Graph} (h : G.Equivalent H) : H.Equivalent G := by
  obtain ⟨f, g, hgf, hfg, hs⟩ := h
  refine ⟨g, f, hfg, hgf, fun t => ?_⟩
  simp only [Graph.rename, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have : u ∈ G.rename f := (hs u).mpr hu
    simp only [Graph.rename, List.mem_map] at this
    obtain ⟨w, hw, rfl⟩ := this
    rw [Triple.rename_inv f g hgf]; exact hw
  · intro ht
    refine ⟨t.rename f, (hs _).mp ?_, Triple.rename_inv f g hgf t⟩
    simp only [Graph.rename, List.mem_map]; exact ⟨t, ht, rfl⟩

/-- Graph equivalence is transitive. -/
theorem Graph.Equivalent.trans {G H K : Graph} (h1 : G.Equivalent H) (h2 : H.Equivalent K) :
    G.Equivalent K := by
  obtain ⟨f, g, hgf, hfg, hs⟩ := h1
  obtain ⟨f', g', hgf', hfg', hs'⟩ := h2
  refine ⟨fun b => f' (f b), fun b => g (g' b), fun b => by simp [hgf', hgf],
    fun b => by simp [hfg, hfg'], fun t => ?_⟩
  have key : ∀ u : Triple, u.rename (fun b => f' (f b)) = (u.rename f).rename f' := by
    intro u; cases u; simp [Triple.rename, Term.rename_comp]
  simp only [Graph.rename, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    apply (hs' _).mp
    simp only [Graph.rename, List.mem_map]
    exact ⟨u.rename f, (hs _).mp (by simp only [Graph.rename, List.mem_map]; exact ⟨u, hu, rfl⟩),
      (key u).symm⟩
  · intro ht
    have := (hs' t).mpr ht
    simp only [Graph.rename, List.mem_map] at this
    obtain ⟨w, hw, rfl⟩ := this
    have := (hs w).mpr hw
    simp only [Graph.rename, List.mem_map] at this
    obtain ⟨u, hu, rfl⟩ := this
    exact ⟨u, hu, key u⟩

theorem Graph.rename_id (G : Graph) : G.rename id = G := by
  induction G with
  | nil => rfl
  | cons t G ih =>
    simp only [Graph.rename, List.map_cons, Triple.rename, Term.rename_id] at *
    rw [ih]

theorem Graph.Equivalent.refl (G : Graph) : G.Equivalent G :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, by rw [Graph.rename_id]; exact fun _ => Iff.rfl⟩

/-! ### §1.1.1 Turtle abbreviations taken as expanded

  "Standard Turtle abbreviations are taken to be expanded into their full form in
  the queried graph and the query ... when a is used in a predicate position it
  is considered to be expanded to rdf:type ... if a Turtle document contains a
  list of the form ( ex:a ex:b ), it is assumed that vocabulary of the queried
  graph contains rdf:first, rdf:rest, and rdf:nil because the expanded form of
  the list is [ rdf:first ex:a; rdf:rest [ rdf:first ex:b; rdf:rest rdf:nil ] ]."
  The Turtle grammar itself is another specification; only the two expansions
  the document names are transcribed.  Blank-node labels for list cells are
  supplied by the caller (`fresh i` for the i-th cell). -/

/-- A predicate token of a Turtle triple: the keyword `a` or an IRI. -/
inductive TurtlePred where
  | a
  | iri (i : IRI)
  deriving DecidableEq, Repr

/-- "when a is used in a predicate position it is considered to be expanded to rdf:type". -/
def TurtlePred.expand : TurtlePred → Term
  | .a => .iri (rdf "type")
  | .iri i => .iri i

/-- Expansion of a Turtle collection `( y1 ... yn )` starting with cell number
  `k`: its main node and its triples (`rdf:nil` for the empty collection). -/
def expandCollection (fresh : Nat → BNode) (k : Nat) : List Term → Term × Graph
  | [] => (.iri (rdf "nil"), [])
  | y :: ys =>
    let r := expandCollection fresh (k + 1) ys
    (.bnode (fresh k),
      ⟨.bnode (fresh k), .iri (rdf "first"), y⟩ :: ⟨.bnode (fresh k), .iri (rdf "rest"), r.1⟩ :: r.2)

/-! ## Simple entailment: a concrete instance (RDF Semantics 2004 §2) -/

/-- Instance of a term / triple / graph under a *total* blank-node map. -/
def Term.inst (σ : BNode → Term) : Term → Term
  | .bnode b => σ b
  | t => t
def Triple.inst (σ : BNode → Term) (t : Triple) : Triple := ⟨t.s.inst σ, t.p.inst σ, t.o.inst σ⟩

/-- Simple entailment, characterised by the Interpolation Lemma of RDF
  Semantics 2004 §2 ("S entails a graph E if and only if a subgraph of S is an
  instance of E").  Used as the concrete instance for the examples; the model
  theory itself is not re-derived here. -/
def simpleEntails (G H : Graph) : Prop := ∃ σ : BNode → Term, ∀ t ∈ H, t.inst σ ∈ G

theorem Term.inst_of_not_bnode (σ : BNode → Term) (t : Term) (h : t.isBNode = false) :
    t.inst σ = t := by
  cases t <;> simp_all [Term.inst, Term.isBNode]

theorem Triple.inst_ground (σ : BNode → Term) (t : Triple) (h : t.ground = true) : t.inst σ = t := by
  simp only [Triple.ground, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp [Triple.inst, Term.inst_of_not_bnode σ _ h1, Term.inst_of_not_bnode σ _ h2,
    Term.inst_of_not_bnode σ _ h3]

/-- For a ground graph `H`, simple entailment is set inclusion. -/
theorem simpleEntails_ground_iff (G H : Graph) (hH : H.ground = true) :
    simpleEntails G H ↔ ∀ t ∈ H, t ∈ G := by
  constructor
  · intro ⟨σ, h⟩ t ht
    have hg : t.ground = true := List.all_eq_true.mp hH t ht
    have := h t ht
    rwa [Triple.inst_ground σ t hg] at this
  · intro h
    exact ⟨fun b => .bnode b, fun t ht => by
      rw [Triple.inst_ground _ t (List.all_eq_true.mp hH t ht)]; exact h t ht⟩

/-- Decision procedure for simple entailment of a ground graph (used by `decide`-style examples). -/
def simpleEntailsGroundB (G H : Graph) : Bool := H.all fun t => G.contains t

theorem simpleEntailsGroundB_sound (G H : Graph) (hH : H.ground = true)
    (h : simpleEntailsGroundB G H = true) : simpleEntails G H := by
  rw [simpleEntails_ground_iff G H hH]
  intro t ht
  have := List.all_eq_true.mp h t ht
  simpa using this

/-! ## 1.3 Extensions to Basic Graph Pattern Matching -/

/-- An entailment relation E between RDF graphs, together with the notion of
  E-consistency, as a PARAMETER.  The fields are the properties this document
  assumes of every entailment relation it uses:
  * `inconsistent_entails`: §1.3 "Since inconsistent graphs entail any triple";
    §4 "an inconsistent graph RDFS entails any consequence".
  * `subgraph`: every graph entails its subgraphs ("Clearly, ex:book1 is an
    answer due to triple (1)", §1.2; all relations extend simple entailment).
  * `mono`: entailment is monotone in the premise (all relations are
    model-theoretic; used for merges, §9).
  * `cut`: a ground entailed triple can be used as a lemma (needed to chain the
    rule applications of §1.2, §4.1).
  * `equiv_left`: invariance under graph equivalence of the premise (used for
    condition 1, Appendix C "E-equivalence to AG ... is immediate"). -/
structure EntailmentRelation where
  entails : Graph → Graph → Prop
  consistent : Graph → Prop
  inconsistent_entails : ∀ G H, ¬ consistent G → entails G H
  subgraph : ∀ G H : Graph, (∀ t ∈ H, t ∈ G) → entails G H
  mono : ∀ G G' H : Graph, (∀ t ∈ G, t ∈ G') → entails G H → entails G' H
  cut : ∀ G H (t : Triple), t.ground = true → entails G [t] → entails (t :: G) H → entails G H
  equiv_left : ∀ G G' H : Graph, G.Equivalent G' → entails G H → entails G' H

/-- E-equivalence of graphs. -/
def EntailmentRelation.Equiv (E : EntailmentRelation) (G H : Graph) : Prop :=
  E.entails G H ∧ E.entails H G

/-- §1.3 "An inconsistent graph is one for which no interpretation exists that
  satisfies all conditions of the semantics that is used." -/
def EntailmentRelation.Inconsistent (E : EntailmentRelation) (G : Graph) : Prop := ¬ E.consistent G

/-- Scoping graph (SPARQL Query §18.3, recalled in Appendix C): "graph-equivalent
  to the active graph AG ... but shares no blank nodes with DS or with the basic
  graph pattern of the query". The dataset is represented by the list of its
  blank nodes `dsBNodes`. -/
def IsScopingGraph (SG AG : Graph) (dsBNodes : List BNode) (B : BGP) : Prop :=
  AG.Equivalent SG ∧ ∀ b ∈ SG.bnodes, b ∉ dsBNodes ∧ b ∉ B.bnodes

/-- §1.3 condition 1: "The scoping graph, SG, corresponding to any E-consistent
  active graph AG is uniquely specified up to RDF graph equivalence and is
  E-equivalent to AG."  (Uniqueness is the second conjunct.) -/
def Condition1 (E : EntailmentRelation) : Prop :=
  ∀ AG ds B SG SG', E.consistent AG → IsScopingGraph SG AG ds B → IsScopingGraph SG' AG ds B →
    SG.Equivalent SG' ∧ E.Equiv SG AG

/-- §1.3 condition 2: "For any basic graph pattern BGP and pattern instance
  mapping P, P(BGP) is well-formed for E."  Stated relative to an answer
  relation `ans SG B μ σ` (the pattern instance mappings that a regime admits)
  and a well-formedness test `wf`. -/
def Condition2 (wf : Graph → Prop) (ans : Graph → BGP → SolMap → InstMap → Prop) : Prop :=
  ∀ SG B μ σ, ans SG B μ σ → ∃ G', InstGraph μ σ B G' ∧ wf G'

/-- Blank nodes of a BGP are renamed apart by `f` (used for "BGP1 ... BGPn all
  equivalent to BGP, none of which share any blank nodes"). -/
def TriplePattern.renameB (f : BNode → BNode) (tp : TriplePattern) : TriplePattern :=
  let r : PTerm → PTerm := fun | .term t => .term (t.rename f) | .var v => .var v
  ⟨r tp.s, r tp.p, r tp.o⟩
def BGP.renameB (f : BNode → BNode) (B : BGP) : BGP := B.map (TriplePattern.renameB f)

/-- §1.3 condition 3: "For any scoping graph SG and answer set {P1 ... Pn} for a
  basic graph pattern BGP, and where {BGP1 .... BGPn} is a set of basic graph
  patterns all equivalent to BGP, none of which share any blank nodes with any
  other or with SG:  SG E-entails (SG ∪ P1(BGP1) ∪ ... ∪ Pn(BGPn))".
  The answer set is a list of pattern instance mappings admitted by `ans`; the
  copies BGPi are given by injective renamings `fs i` with pairwise disjoint
  ranges, disjoint from the blank nodes of SG. -/
def Condition3 (E : EntailmentRelation) (ans : Graph → BGP → SolMap → InstMap → Prop) : Prop :=
  ∀ SG B (Ps : List (SolMap × InstMap)) (fs : Nat → BNode → BNode) (Gs : List Graph),
    (∀ P ∈ Ps, ans SG B P.1 P.2) →
    (∀ i, ∀ b c, fs i b = fs i c → b = c) →
    (∀ i j b c, i ≠ j → fs i b ≠ fs j c) →
    (∀ i b, b ∈ B.bnodes → .bnode (fs i b) ∉ SG.terms) →
    Gs.length = Ps.length →
    (∀ i (h1 : i < Ps.length) (h2 : i < Gs.length),
      InstGraph Ps[i].1 (fun b => Ps[i].2 b) (B.renameB (fs i)) Gs[i]) →
    E.entails SG (SG ++ Gs.flatten)

/-- §1.3 condition 4, SHOULD part (finiteness, the reading Appendix C argues):
  for every SG and BGP, the set of solution mappings is finite — all solutions lie
  in some finite list. "Each SPARQL extension MUST provide conditions on answer
  sets which guarantee that the set of triples obtained by instantiating BGP with
  each solution μ is uniquely specified up to RDF graph equivalence, and SHOULD
  provide further conditions to prevent trivial infinite answers".  The MUST
  (uniqueness) part is `Condition4Unique`. -/
def Condition4Finite (sol : Graph → BGP → SolMap → Prop) : Prop :=
  ∀ SG B, ∃ l : List (List (Var × Term)), ∀ μ, sol SG B μ → (B.vars.map fun v => (v, μ v)) ∈
    l.map (fun a => a.map fun p => (p.1, some p.2))

/-- Finiteness of bindings (the form Appendix C argues: "bindings are only taken
  from a vocabulary defined for the regime"): every value of every solution lies
  in one finite list depending only on SG and BGP. -/
def BindingsFinite (sol : Graph → BGP → SolMap → Prop) : Prop :=
  ∀ SG B, ∃ l : List Term, ∀ μ, sol SG B μ → ∀ v t, μ v = some t → t ∈ l

/-- A solution mapping with its blank-node values renamed by `f`. -/
def SolMap.rename (f : BNode → BNode) (μ : SolMap) : SolMap := fun v => (μ v).map (Term.rename f)

/-- §1.3 condition 4, MUST part: "the set of triples obtained by instantiating
  BGP with each solution μ is uniquely specified up to RDF graph equivalence".
  Formal reading: the answers depend on the scoping graph only up to RDF graph
  equivalence — if SG' is SG with its blank nodes renamed by a bijection f, then
  μ is a solution from SG exactly when μ with f applied to its values is a
  solution from SG'.  Statement only (not proved for any regime; see the
  coverage file, "Stated claims not proved"). -/
def Condition4Unique (sol : Graph → BGP → SolMap → Prop) : Prop :=
  ∀ (SG SG' : Graph) (B : BGP) (f g : BNode → BNode),
    (∀ b, g (f b) = b) → (∀ b, f (g b) = b) → Graph.SetEq (SG.rename f) SG' →
    (∀ b ∈ B.bnodes, f b = b) →
    ∀ μ, sol SG B μ ↔ sol SG' B (μ.rename f)

/-- §1.3 condition 4 in full: the MUST part (uniqueness) and the SHOULD part
  (no trivial infinite answers, read as finiteness). -/
def Condition4 (sol : Graph → BGP → SolMap → Prop) : Prop :=
  Condition4Unique sol ∧ Condition4Finite sol

/-! ## 1.4 Parts of an Entailment Regime -/

/-- Obligation levels (RFC 2119) used in the Illegal Handling and Inconsistency rows. -/
inductive Obligation where
  | must | should | may
  deriving DecidableEq, Repr

/-- Possible responses of a system (SPARQL Protocol faults and the generic
  "error"/"warning" of the regime tables). -/
inductive Response where
  | malformedQuery          -- "MUST raise a MalformedQuery fault"
  | queryRequestRefused     -- "MUST raise a QueryRequestRefused fault"
  | error                   -- OWL Direct "MUST raise an error"
  | warning                 -- "or issue a warning"
  deriving DecidableEq, Repr

/-- The facts about a request that the Illegal Handling and Inconsistency rows
  refer to. -/
structure Situation where
  querySyntaxOK : Bool          -- query free of syntax errors
  graphSyntaxOK : Bool          -- queried graph free of syntax errors
  graphLegal : Bool             -- graph legal for the regime (beyond syntax)
  queryLegal : Bool             -- query legal for the regime (beyond syntax)
  consistent : Bool             -- active graph consistent under the regime's semantics
  incompatibilityDetected : Bool -- "it determines that the data or query is not compatible with the request"
  deriving DecidableEq, Repr

/-- One normative handling rule: when `trigger` holds, the system `level`
  respond with one of `responses`. -/
structure HandlingRule where
  trigger : Situation → Bool
  level : Obligation
  responses : List Response

/-- A response conforms to a rule set if every triggered MUST rule is answered
  with one of its responses (SHOULD/MAY rules permit but do not require). -/
def Conforms (rules : List HandlingRule) (sit : Situation) (resp : Option Response) : Prop :=
  ∀ r ∈ rules, r.trigger sit = true → r.level = .must → ∃ x ∈ r.responses, resp = some x

/-- A response is permitted if it is required or allowed by some triggered rule. -/
def Permitted (rules : List HandlingRule) (sit : Situation) (resp : Response) : Prop :=
  ∃ r ∈ rules, r.trigger sit = true ∧ resp ∈ r.responses

/-- §1.4 "Each entailment regime is defined in a table describing the following
  items: Name, IRI, Legal Graphs, Legal Queries, Illegal Handling, Entailment,
  Inconsistency, Query Answers."  Queries are represented by the list of their
  BGPs (the only part a regime inspects) plus a syntax flag.  `solution` is the
  Query Answers row (a solution mapping is a solution for BGP from SG);
  `multiplicity` its multiplicity clause. -/
structure EntailmentRegime where
  name : String
  iri : IRI
  legalGraph : Graph → Prop
  legalQuery : List BGP → Graph → Prop
  illegalHandling : List HandlingRule
  entailment : EntailmentRelation
  inconsistency : List HandlingRule
  solution : Graph → BGP → SolMap → Prop
  multiplicity : Graph → BGP → SolMap → Nat → Prop

/-- §1.4 "IRI: ... sd:defaultEntailmentRegime ... sd:entailmentRegime" and
  §6.4.4 "sd:defaultSupportedEntailmentProfile or sd:supportedEntailmentProfile". -/
def sdNS : String := "http://www.w3.org/ns/sparql-service-description#"
def sdDefaultEntailmentRegime : IRI := sdNS ++ "defaultEntailmentRegime"
def sdEntailmentRegime : IRI := sdNS ++ "entailmentRegime"
def sdDefaultSupportedEntailmentProfile : IRI := sdNS ++ "defaultSupportedEntailmentProfile"
def sdSupportedEntailmentProfile : IRI := sdNS ++ "supportedEntailmentProfile"

/-- Standard illegal-handling row shared by the RDF, RDFS, D, OWL RDF-Based and
  RIF regimes: "In case the query is illegal (syntax errors), the system MUST
  raise a MalformedQuery fault. In case the queried graph is illegal (syntax
  errors), the system MUST raise a QueryRequestRefused fault." -/
def standardIllegalHandling : List HandlingRule :=
  [ ⟨fun s => !s.querySyntaxOK, .must, [.malformedQuery]⟩,
    ⟨fun s => !s.graphSyntaxOK, .must, [.queryRequestRefused]⟩ ]

/-- Inconsistency row of RDFS, D and OWL RDF-Based: "an implementation MAY raise
  a QueryRequestRefused fault or issue a warning and it SHOULD generate such a
  fault or warning if, in the course of processing, it determines that the data
  or query is not compatible with the request." -/
def mayRefuseInconsistency : List HandlingRule :=
  [ ⟨fun s => !s.consistent, .may, [.queryRequestRefused, .warning]⟩,
    ⟨fun s => s.incompatibilityDetected, .should, [.queryRequestRefused, .warning]⟩ ]

/-- Inconsistency row of RDF and RIF: "no inconsistency handling is required". -/
def noInconsistencyHandling : List HandlingRule := []

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
