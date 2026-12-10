/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Syntax

  Complete Lean translation of W3C "RDF 1.1 Semantics" (REC 25 February 2014,
  https://www.w3.org/TR/rdf11-mt/), part 1 of 5: the syntax the semantics is stated over
  (Section 4 "Notation and Terminology", Section 4.1 "Shared blank nodes, unions and
  merges"), the RDF and RDFS vocabularies (tables in Sections 8, 9, Appendix D) and the
  axiomatic triples (Sections 8 and 9) as data.

  Coverage table: audit/semweb/coverage/rdf-semantics.md.

  Modelling notes.
  * The RDF abstract syntax is defined in RDF 1.1 Concepts, which the Semantics document
    takes as given ("all as defined in the companion RDF Concepts specification").  We take
    a minimal faithful version: IRIs (a concrete type with one constructor per IRI the
    document names, `rdf:_n` as `cmp n`, and `other s` for every other IRI), blank nodes
    (natural numbers), literals (a lexical form with a datatype IRI, or a lexical form with
    a language tag).  IRI syntax, IRI resolution and BCP 47 tag syntax are not modelled.
  * Section 4: "All the definitions in this document apply unchanged to generalized RDF
    triples, graphs, and datasets."  Triples are therefore generalized (any term in any
    position); `Triple.IsRdf` is the well-formedness predicate for (non-generalized) RDF.
  * Graphs are sets of triples, possibly infinite (the document discusses infinite graphs
    under "compactness"): `Graph := Triple → Prop`.  Finite graphs are written as lists and
    coerced with `ofList`.
-/

set_option linter.unusedSimpArgs false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## IRIs and the RDF / RDFS / XSD vocabularies -/

/-- IRIs.  Every IRI the document names has its own constructor; `cmp n` is `rdf:_n`
    (container membership property IRIs are `rdf:_1, rdf:_2, ...`, so `cmp 0` is the
    ordinary rdf:-namespace IRI `rdf:_0`); `other s` is any other IRI (examples use
    `other "ex:a"`). -/
inductive Iri where
  -- RDF vocabulary (Section 8 table, Appendix D tables)
  | type | subject | predicate | object | first | rest | value | nil | List
  | langString | Property | Statement | XMLLiteral | HTML | PlainLiteral | Alt | Bag | Seq
  | cmp (n : Nat)
  -- RDFS vocabulary (Section 9 table)
  | domain | range | Resource | Literal | Datatype | Class | subClassOf | subPropertyOf
  | member | Container | ContainerMembershipProperty | comment | seeAlso | isDefinedBy | label
  -- XML Schema datatype IRIs used in the document's examples
  | xsdString | xsdInteger | xsdDecimal | xsdBoolean
  -- everything else
  | other (s : String)
  deriving DecidableEq, Repr

/-- Container membership property IRIs `rdf:_1, rdf:_2, ...` (Section 8, Appendix A). -/
def Iri.isCmp : Iri → Bool
  | .cmp n => decide (1 ≤ n)
  | _ => false

/-- Section 8, table "RDF vocabulary": `rdf:type rdf:subject rdf:predicate rdf:object
    rdf:first rdf:rest rdf:value rdf:nil rdf:List rdf:langString rdf:Property rdf:_1 rdf:_2
    ...`.  The infinite tail is the predicate `isCmp`. -/
def rdfVocabulary (i : Iri) : Prop :=
  i ∈ [Iri.type, .subject, .predicate, .object, .first, .rest, .value, .nil, .List,
       .langString, .Property] ∨ i.isCmp = true

/-- Section 9, table "RDFS vocabulary". -/
def rdfsVocabulary : List Iri :=
  [.domain, .range, .Resource, .Literal, .Datatype, .Class, .subClassOf, .subPropertyOf,
   .member, .Container, .ContainerMembershipProperty, .comment, .seeAlso, .isDefinedBy,
   .label]

/-- Appendix D.1, table "RDF reification vocabulary". -/
def reificationVocabulary : List Iri := [.Statement, .subject, .predicate, .object]

/-- Appendix D.2, table "RDF(S) Container Vocabulary" (plus all `rdf:_n`). -/
def containerVocabulary (i : Iri) : Prop :=
  i ∈ [Iri.Seq, .Bag, .Alt, .member, .Container, .ContainerMembershipProperty] ∨
    i.isCmp = true

/-- Appendix D.3, table "RDF Collection Vocabulary". -/
def collectionVocabulary : List Iri := [.List, .first, .rest, .nil]

/-! ## Terms, literals, triples (Section 4) -/

/-! Blank nodes.  "Blank nodes have no particular identity beyond their location in a
    graph"; a natural number names one (type `Nat` below). -/

/-- Literals (RDF 1.1 Concepts Section 3.3; Semantics Section 7: "with one exception, RDF
    literals combine a string and an IRI identifying a datatype. The exception is
    language-tagged strings, which have two syntactic components, a string and a language
    tag, and are assigned the type rdf:langString"). -/
inductive Literal where
  | typed (lex : String) (dt : Iri)
  | lang (lex : String) (tag : String)
  deriving DecidableEq, Repr

/-- The datatype IRI of a literal (language-tagged strings have type rdf:langString). -/
def Literal.dt : Literal → Iri
  | .typed _ d => d
  | .lang _ _ => .langString

/-- The lexical form of a literal. -/
def Literal.lex : Literal → String
  | .typed s _ => s
  | .lang s _ => s

/-- RDF terms: IRIs, blank nodes, literals. -/
inductive Term where
  | iri (i : Iri)
  | bnode (b : Nat)
  | lit (l : Literal)
  deriving DecidableEq, Repr

/-- Section 4: "A name is any IRI or literal." -/
def Term.isName : Term → Bool
  | .bnode _ => false
  | _ => true

def Term.isBlank : Term → Bool
  | .bnode _ => true
  | _ => false

/-- Section 4: "A typed literal contains two names: itself and its internal type IRI."
    `Term.names t n` says that name `n` occurs in term `t`. -/
def Term.names : Term → Term → Prop
  | .iri i, n => n = .iri i
  | .bnode _, _ => False
  | .lit l, n => n = .lit l ∨ n = .iri l.dt

/-- An IRI occurs in a term (directly or as the datatype IRI of a literal). -/
def Term.hasIri (t : Term) (i : Iri) : Prop := t.names (.iri i)

/-- (Generalized) RDF triple: "a triple <x, y, z> where x and z can be an IRI, a blank node
    or a literal, and y can be an IRI or a blank node" in the commented-out text of
    Appendix A; the normative choice "following exactly the terms used in [OWL2-PROFILES]"
    allows any term in any position, which is what this structure allows. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- An RDF (non-generalized) triple: subject IRI or blank node, predicate IRI
    (RDF 1.1 Concepts 3.1). -/
def Triple.IsRdf (t : Triple) : Prop :=
  ((∃ i, t.s = .iri i) ∨ (∃ b, t.s = .bnode b)) ∧ (∃ i, t.p = .iri i)

/-- Graphs are sets of (generalized) triples. -/
abbrev Graph := Triple → Prop

/-- A finite graph written as a list. -/
def ofList (l : List Triple) : Graph := fun t => t ∈ l

/-- An RDF graph (non-generalized): all its triples are RDF triples. -/
def Graph.IsRdf (G : Graph) : Prop := ∀ t, G t → t.IsRdf

/-- Name `n` occurs in a triple. -/
def Triple.names (t : Triple) (n : Term) : Prop := t.s.names n ∨ t.p.names n ∨ t.o.names n

/-- Blank node `b` occurs in a triple. -/
def Triple.hasNat (t : Triple) (b : Nat) : Prop :=
  t.s = .bnode b ∨ t.p = .bnode b ∨ t.o = .bnode b

/-- Section 4: "A vocabulary is a set of names." The vocabulary of a graph. -/
def Graph.vocab (G : Graph) (n : Term) : Prop := ∃ t, G t ∧ t.names n

/-- Blank nodes of a graph. -/
def Graph.bnodes (G : Graph) (b : Nat) : Prop := ∃ t, G t ∧ t.hasNat b

/-- IRI `i` occurs in graph `G`. -/
def Graph.hasIri (G : Graph) (i : Iri) : Prop := G.vocab (.iri i)

/-- Section 4: "The empty graph is the empty set of triples." -/
def emptyGraph : Graph := fun _ => False

/-- Section 4: "A subgraph of an RDF graph is a subset of the triples in the graph." -/
def Graph.Subgraph (H G : Graph) : Prop := ∀ t, H t → G t

/-- "A triple is identified with the singleton set containing it". -/
def Triple.toGraph (t : Triple) : Graph := fun u => u = t

/-- "A proper subgraph is a proper subset of the triples in the graph." -/
def Graph.ProperSubgraph (H G : Graph) : Prop := H.Subgraph G ∧ ∃ t, G t ∧ ¬ H t

/-- Section 4: "A ground RDF graph is one that contains no blank nodes." -/
def Graph.Ground (G : Graph) : Prop := ∀ b, ¬ G.bnodes b

def Triple.Ground (t : Triple) : Prop := ∀ b, ¬ t.hasNat b

/-- Union of graphs. -/
def Graph.union (G H : Graph) : Graph := fun t => G t ∨ H t

/-! ## Instances (Section 4) -/

/-- Applying a mapping M from blank nodes to terms ("a functional mapping from a set of
    blank nodes to some set of literals, blank nodes and IRIs").  A total map on all blank
    nodes is used; a blank node "not replaced" is mapped to itself. -/
def Term.inst (M : Nat → Term) : Term → Term
  | .bnode b => M b
  | t => t

def Triple.inst (M : Nat → Term) (t : Triple) : Triple :=
  ⟨t.s.inst M, t.p.inst M, t.o.inst M⟩

/-- The image M(G) of a graph under an instance mapping. -/
def Graph.inst (M : Nat → Term) (G : Graph) : Graph :=
  fun t => ∃ u, G u ∧ t = u.inst M

/-- Section 4: "Any graph obtained from a graph G by replacing some or all of the blank
    nodes N in G by M(N) is an instance of G." -/
def Graph.InstanceOf (H G : Graph) : Prop := ∃ M : Nat → Term, H = G.inst M

/-- Section 4: "An instance with respect to a vocabulary V is an instance in which all the
    names in the instance that were substituted for blank nodes in the original are names
    from V." -/
def Graph.InstanceWrt (H G : Graph) (V : Term → Prop) : Prop :=
  ∃ M : Nat → Term, H = G.inst M ∧
    ∀ b, G.bnodes b → (M b).isName = true → V (M b)

/-- Section 4: "A proper instance of a graph is an instance in which a blank node has been
    replaced by a name, or two blank nodes in the graph have been mapped into the same node
    in the instance." -/
def Graph.ProperInstanceOf (H G : Graph) : Prop :=
  ∃ M : Nat → Term, H = G.inst M ∧
    ((∃ b, G.bnodes b ∧ (M b).isName = true) ∨
     (∃ b c, G.bnodes b ∧ G.bnodes c ∧ b ≠ c ∧ M b = M c))

/-- Renaming of blank nodes by a function on blank nodes. -/
def renameB (f : Nat → Nat) : Nat → Term := fun b => .bnode (f b)

/-- Section 4: "Two graphs are isomorphic when each maps into the other by a 1:1 mapping on
    blank nodes."  Read as: G is mapped *onto* H by a blank-node renaming that is 1:1 on
    the blank nodes of G (see Observations in the coverage file: "maps into" is read as
    "onto"). -/
def Graph.Iso (G H : Graph) : Prop :=
  ∃ f : Nat → Nat, (∀ a b, G.bnodes a → G.bnodes b → f a = f b → a = b) ∧
    H = G.inst (renameB f)

/-- Section 4: "An RDF graph is lean if it has no instance which is a proper subgraph of
    itself." -/
def Graph.Lean (G : Graph) : Prop := ∀ H : Graph, H.InstanceOf G → ¬ H.ProperSubgraph G

/-! ### Merge (Section 4.1) -/

/-- Section 4.1: "merging, takes the union after forcing any shared blank nodes, which
    occur in more than one graph, to be distinct in each graph."  Standardizing apart is
    done by the renaming b ↦ 2b on the first graph and b ↦ 2b+1 on the second. -/
def Graph.merge (G H : Graph) : Graph :=
  (G.inst (renameB (fun b => 2 * b))).union (H.inst (renameB (fun b => 2 * b + 1)))

/-! ### Basic facts stated in Section 4 -/

theorem Term.inst_id (t : Term) : t.inst Term.bnode = t := by cases t <;> rfl

theorem Triple.inst_id (t : Triple) : t.inst Term.bnode = t := by
  cases t; simp [Triple.inst, Term.inst_id]

theorem Term.inst_comp (M N : Nat → Term) (t : Term) :
    (t.inst M).inst N = t.inst (fun b => (M b).inst N) := by cases t <;> rfl

theorem Triple.inst_comp (M N : Nat → Term) (t : Triple) :
    (t.inst M).inst N = t.inst (fun b => (M b).inst N) := by
  simp [Triple.inst, Term.inst_comp]

theorem Graph.inst_comp (M N : Nat → Term) (G : Graph) :
    (G.inst M).inst N = G.inst (fun b => (M b).inst N) := by
  funext t
  apply propext
  constructor
  · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, Triple.inst_comp _ _ _⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v.inst M, ⟨v, hv, rfl⟩, (Triple.inst_comp _ _ _).symm⟩

/-- Section 4: "Any graph is an instance of itself". -/
theorem Graph.instanceOf_refl (G : Graph) : G.InstanceOf G := by
  refine ⟨Term.bnode, ?_⟩
  funext t; apply propext
  constructor
  · intro h; exact ⟨t, h, (Triple.inst_id t).symm⟩
  · rintro ⟨u, hu, rfl⟩; rw [Triple.inst_id]; exact hu

/-- Section 4: "an instance of an instance of G is an instance of G". -/
theorem Graph.instanceOf_trans {G H K : Graph} (h1 : H.InstanceOf G) (h2 : K.InstanceOf H) :
    K.InstanceOf G := by
  obtain ⟨M, rfl⟩ := h1
  obtain ⟨N, rfl⟩ := h2
  exact ⟨_, Graph.inst_comp M N G⟩

/-- Section 4: "if H is an instance of G then every triple in H is an instance of at least
    one triple in G". -/
theorem Graph.instance_triples {G H : Graph} (h : H.InstanceOf G) :
    ∀ t, H t → ∃ u M, G u ∧ t = u.inst M := by
  obtain ⟨M, rfl⟩ := h
  rintro t ⟨u, hu, rfl⟩
  exact ⟨u, M, hu, rfl⟩

/-- Instances of ground triples are the triples themselves. -/
theorem Triple.inst_ground {t : Triple} (h : t.Ground) (M : Nat → Term) : t.inst M = t := by
  obtain ⟨s, p, o⟩ := t
  have hs : ∀ b, s ≠ .bnode b := fun b e => h b (Or.inl e)
  have hp : ∀ b, p ≠ .bnode b := fun b e => h b (Or.inr (Or.inl e))
  have ho : ∀ b, o ≠ .bnode b := fun b e => h b (Or.inr (Or.inr e))
  have key : ∀ x : Term, (∀ b, x ≠ .bnode b) → x.inst M = x := by
    intro x hx; cases x with
    | bnode b => exact absurd rfl (hx b)
    | _ => rfl
  simp [Triple.inst, key s hs, key p hp, key o ho]

/-- Section 4: "Ground graphs are lean." -/
theorem Graph.ground_lean (G : Graph) (hG : G.Ground) : G.Lean := by
  rintro H ⟨M, rfl⟩ ⟨_, t, ht, hn⟩
  apply hn
  refine ⟨t, ht, ?_⟩
  exact (Triple.inst_ground (fun b hb => hG b ⟨t, ht, hb⟩) M).symm

/-- Section 4: "Isomorphic graphs are mutual instances": an isomorphic image is an
    instance (the other direction is the 1:1 inverse; not formalised). -/
theorem Graph.iso_instance {G H : Graph} (h : G.Iso H) : H.InstanceOf G := by
  obtain ⟨f, _, rfl⟩ := h; exact ⟨_, rfl⟩

/-- Section 4.1: "The union is always an instance of the merge." -/
theorem Graph.union_instance_merge (G H : Graph) : (G.union H).InstanceOf (G.merge H) := by
  refine ⟨fun b => .bnode (b / 2), ?_⟩
  funext t; apply propext
  have e1 : ∀ u : Triple, (u.inst (renameB (fun b => 2 * b))).inst (fun b => .bnode (b / 2)) = u := by
    intro u; rw [Triple.inst_comp]
    have : (fun b => ((renameB (fun b => 2 * b)) b).inst (fun b => Term.bnode (b / 2))) = Term.bnode := by
      funext b; show Term.bnode ((2 * b) / 2) = Term.bnode b; congr 1; omega
    rw [this, Triple.inst_id]
  have e2 : ∀ u : Triple, (u.inst (renameB (fun b => 2 * b + 1))).inst (fun b => .bnode (b / 2)) = u := by
    intro u; rw [Triple.inst_comp]
    have : (fun b => ((renameB (fun b => 2 * b + 1)) b).inst (fun b => Term.bnode (b / 2))) = Term.bnode := by
      funext b; show Term.bnode ((2 * b + 1) / 2) = Term.bnode b; congr 1; omega
    rw [this, Triple.inst_id]
  constructor
  · rintro (h | h)
    · exact ⟨_, Or.inl ⟨t, h, rfl⟩, (e1 t).symm⟩
    · exact ⟨_, Or.inr ⟨t, h, rfl⟩, (e2 t).symm⟩
  · rintro ⟨u, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
    · rw [e1]; exact Or.inl hv
    · rw [e2]; exact Or.inr hv

/-- Instance mappings only matter on the blank nodes of the triple. -/
theorem Triple.inst_congr {t : Triple} {M N : Nat → Term} (h : ∀ b, t.hasNat b → M b = N b) :
    t.inst M = t.inst N := by
  obtain ⟨s, p, o⟩ := t
  have key : ∀ x : Term, (∀ b, x = .bnode b → M b = N b) → x.inst M = x.inst N := by
    intro x hx; cases x with
    | bnode b => exact hx b rfl
    | _ => rfl
  simp only [Triple.inst]
  rw [key s (fun b e => h b (Or.inl e)), key p (fun b e => h b (Or.inr (Or.inl e))),
    key o (fun b e => h b (Or.inr (Or.inr e)))]

/-- Section 4.1: "If graphs have no blank nodes in common, then their merge and union are
    identical" (up to isomorphism, which the document identifies with identity). -/
theorem Graph.merge_iso_union (G H : Graph) (hd : ∀ b, G.bnodes b → ¬ H.bnodes b) :
    (G.union H).Iso (G.merge H) := by
  classical
  let f : Nat → Nat := fun b => if G.bnodes b then 2 * b else 2 * b + 1
  refine ⟨f, ?_, ?_⟩
  · intro a b _ _ hab
    simp only [f] at hab
    by_cases ha : G.bnodes a <;> by_cases hb : G.bnodes b
    · simp only [ha, hb, ite_true, ite_false] at hab; omega
    · simp only [ha, hb, ite_true, ite_false] at hab; omega
    · simp only [ha, hb, ite_true, ite_false] at hab; omega
    · simp only [ha, hb, ite_true, ite_false] at hab; omega
  · funext t; apply propext
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · refine ⟨u, Or.inl hu, ?_⟩
        apply Triple.inst_congr
        intro b hb
        have : G.bnodes b := ⟨u, hu, hb⟩
        simp [renameB, f, this]
      · refine ⟨u, Or.inr hu, ?_⟩
        apply Triple.inst_congr
        intro b hb
        have : ¬ G.bnodes b := fun h => hd b h ⟨u, hu, hb⟩
        simp [renameB, f, this]
    · rintro ⟨u, (hu | hu), rfl⟩
      · refine Or.inl ⟨u, hu, ?_⟩
        apply Triple.inst_congr
        intro b hb
        have : G.bnodes b := ⟨u, hu, hb⟩
        simp [renameB, f, this]
      · refine Or.inr ⟨u, hu, ?_⟩
        apply Triple.inst_congr
        intro b hb
        have : ¬ G.bnodes b := fun h => hd b h ⟨u, hu, hb⟩
        simp [renameB, f, this]

/-! ### The lean / non-lean examples of Section 4 -/

abbrev exI (s : String) : Term := .iri (.other s)

/-- Section 4 example: `ex:a ex:p _:x . _:y ex:p _:x .` "is not lean". -/
def nonLeanEx : List Triple := [⟨exI "ex:a", exI "ex:p", .bnode 0⟩, ⟨.bnode 1, exI "ex:p", .bnode 0⟩]

/-- Section 4 example: `ex:a ex:p _:x . _:x ex:p _:x .` "is lean". -/
def leanEx : List Triple := [⟨exI "ex:a", exI "ex:p", .bnode 0⟩, ⟨.bnode 0, exI "ex:p", .bnode 0⟩]

theorem nonLeanEx_not_lean : ¬ (ofList nonLeanEx).Lean := by
  intro h
  apply h ((ofList nonLeanEx).inst (fun b => if b = 1 then exI "ex:a" else .bnode b)) ⟨_, rfl⟩
  constructor
  · rintro t ⟨u, hu, rfl⟩
    simp only [ofList, nonLeanEx, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp [ofList, nonLeanEx, Triple.inst, Term.inst, exI]
  · refine ⟨⟨.bnode 1, exI "ex:p", .bnode 0⟩, by simp [ofList, nonLeanEx], ?_⟩
    rintro ⟨u, hu, he⟩
    simp only [ofList, nonLeanEx, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp [Triple.inst, Term.inst, exI] at he

theorem leanEx_lean : (ofList leanEx).Lean := by
  rintro H ⟨M, rfl⟩ ⟨hsub, t, ht, hn⟩
  -- the image of `_:x ex:p _:x` is `M x ex:p M x`, which must be in the graph, so M x = _:x
  have h2 := hsub _ ⟨⟨.bnode 0, exI "ex:p", .bnode 0⟩, by simp [ofList, leanEx], rfl⟩
  simp only [ofList, leanEx, List.mem_cons, List.not_mem_nil, or_false, Triple.inst,
    Term.inst, Triple.mk.injEq] at h2
  have hM : M 0 = .bnode 0 := by
    rcases h2 with ⟨h, _, h'⟩ | ⟨h, _, _⟩
    · rw [h] at h'; simp [exI] at h'
    · exact h
  apply hn
  simp only [ofList, leanEx, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨⟨exI "ex:a", exI "ex:p", .bnode 0⟩, by simp [ofList, leanEx],
      by simp [Triple.inst, Term.inst, hM]⟩
  · exact ⟨⟨.bnode 0, exI "ex:p", .bnode 0⟩, by simp [ofList, leanEx],
      by simp [Triple.inst, Term.inst, hM]⟩

/-! ## Axiomatic triples (Sections 8 and 9), as data -/

def tri (a b c : Iri) : Triple := ⟨.iri a, .iri b, .iri c⟩

/-- Section 8, "RDF axioms", the finitely many triples without container membership
    property IRIs. -/
def rdfAxiomsBase : List Triple :=
  [tri .type .type .Property, tri .subject .type .Property, tri .predicate .type .Property,
   tri .object .type .Property, tri .first .type .Property, tri .rest .type .Property,
   tri .value .type .Property, tri .nil .type .List]

/-- Section 8, "RDF axioms" for `rdf:_n`: `rdf:_n rdf:type rdf:Property .` -/
def rdfAxiomsCmp (n : Nat) : List Triple := [tri (.cmp n) .type .Property]

/-- Section 8: the infinite set of RDF axioms. -/
def rdfAxioms : Graph := fun t => t ∈ rdfAxiomsBase ∨ ∃ n, 1 ≤ n ∧ t ∈ rdfAxiomsCmp n

/-- Section 9, "RDFS axiomatic triples", those without container membership IRIs, in
    document order. -/
def rdfsAxiomsBase : List Triple :=
  [tri .type .domain .Resource, tri .domain .domain .Property, tri .range .domain .Property,
   tri .subPropertyOf .domain .Property, tri .subClassOf .domain .Class,
   tri .subject .domain .Statement, tri .predicate .domain .Statement,
   tri .object .domain .Statement, tri .member .domain .Resource, tri .first .domain .List,
   tri .rest .domain .List, tri .seeAlso .domain .Resource, tri .isDefinedBy .domain .Resource,
   tri .comment .domain .Resource, tri .label .domain .Resource, tri .value .domain .Resource,
   tri .type .range .Class, tri .domain .range .Class, tri .range .range .Class,
   tri .subPropertyOf .range .Property, tri .subClassOf .range .Class,
   tri .subject .range .Resource, tri .predicate .range .Resource, tri .object .range .Resource,
   tri .member .range .Resource, tri .first .range .Resource, tri .rest .range .List,
   tri .seeAlso .range .Resource, tri .isDefinedBy .range .Resource,
   tri .comment .range .Literal, tri .label .range .Literal, tri .value .range .Resource,
   tri .Alt .subClassOf .Container, tri .Bag .subClassOf .Container,
   tri .Seq .subClassOf .Container, tri .ContainerMembershipProperty .subClassOf .Property,
   tri .isDefinedBy .subPropertyOf .seeAlso, tri .Datatype .subClassOf .Class]

/-- Section 9, RDFS axiomatic triples for `rdf:_n`. -/
def rdfsAxiomsCmp (n : Nat) : List Triple :=
  [tri (.cmp n) .type .ContainerMembershipProperty, tri (.cmp n) .domain .Resource,
   tri (.cmp n) .range .Resource]

/-- Section 9: the infinite set of RDFS axiomatic triples. -/
def rdfsAxioms : Graph := fun t => t ∈ rdfsAxiomsBase ∨ ∃ n, 1 ≤ n ∧ t ∈ rdfsAxiomsCmp n

/-- Section 9, table "Some rdfs-valid triples" ("This is not a complete set"). -/
def rdfsValidTriples : List Triple :=
  [tri .Resource .type .Class, tri .Class .type .Class, tri .Literal .type .Class,
   tri .XMLLiteral .type .Class, tri .HTML .type .Class, tri .Datatype .type .Class,
   tri .Seq .type .Class, tri .Bag .type .Class, tri .Alt .type .Class,
   tri .Container .type .Class, tri .List .type .Class,
   tri .ContainerMembershipProperty .type .Class, tri .Property .type .Class,
   tri .Statement .type .Class, tri .domain .type .Property, tri .range .type .Property,
   tri .subPropertyOf .type .Property, tri .subClassOf .type .Property,
   tri .member .type .Property, tri .seeAlso .type .Property, tri .isDefinedBy .type .Property,
   tri .comment .type .Property, tri .label .type .Property]

theorem rdfAxiomsBase_length : rdfAxiomsBase.length = 8 := rfl
theorem rdfsAxiomsBase_length : rdfsAxiomsBase.length = 38 := rfl
theorem rdfsValidTriples_length : rdfsValidTriples.length = 23 := rfl

/-- All axiomatic triples are ground (no blank nodes). -/
theorem rdfAxioms_ground : rdfAxioms.Ground := by
  rintro b ⟨t, ht, hb⟩
  rcases ht with ht | ⟨n, _, ht⟩
  · simp only [rdfAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Triple.hasNat, tri] at hb
  · simp only [rdfAxiomsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; simp [Triple.hasNat, tri] at hb

theorem tri_ground (a b c : Iri) : (tri a b c).Ground := by
  intro x h; simp [Triple.hasNat, tri] at h

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
