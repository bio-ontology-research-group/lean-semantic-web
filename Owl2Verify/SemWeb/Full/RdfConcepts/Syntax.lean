/-!
  Owl2Verify.SemWeb.Full.RdfConcepts.Syntax

  RDF 1.1 Concepts and Abstract Syntax (W3C Recommendation 25 February 2014),
  https://www.w3.org/TR/rdf11-concepts/ : sections 1.7, 3.1-3.5, 4 (without comparison),
  4.2, 6 and 7.  Comparison (3.6, 4.1) is in `Comparison.lean`, datatypes (3.3 literal
  value, 5) in `Datatypes.lean`.

  Modelling decisions
  * Everything the document delegates to another specification is a field of `Params`
    (RFC 3987 IRI syntax, RFC 3986 resolution, BCP 47 well-formedness, Unicode NFC).
  * The set of blank nodes is "arbitrary" (section 3.4): it is a type parameter `B`.
  * An RDF graph is a set of triples: `Graph B := Triple B → Prop` (no finiteness).
    A *generalized* triple (section 7) is the unrestricted `Triple`; an RDF triple is a
    `Triple` satisfying `Triple.Wf`.
-/

namespace Owl2Verify.SemWeb.Full.RdfConcepts

/-! ## Delegated specifications -/

/-- Parameters for everything the document takes from other specifications
    (section 3.2 RFC 3987, section 3.3 BCP 47 and NFC, "Relative IRIs" RFC 3986).
    No behaviour is invented: only the properties the document assumes are fields. -/
structure Params where
  /-- Section 3.2: "a Unicode string that conforms to the syntax defined in RFC 3987"
      (the `IRI` production: absolute, with optional fragment). -/
  isIRI : String → Prop
  /-- RFC 3987 `IRI-reference` production (IRI or relative reference). -/
  isIRIRef : String → Prop
  /-- Section 3.3: language tag "well-formed according to section 2.2.9 of [BCP47]". -/
  isLangTag : String → Prop
  /-- Section 3.3: "a lexical form ... which SHOULD be in Normal Form C [NFC]". -/
  isNFC : String → Prop
  /-- Section 3.2 "Relative IRIs ... must be resolved against a base IRI to make them
      absolute" (RFC 3986 section 5). -/
  resolve : String → String → String
  iri_isRef : ∀ s, isIRI s → isIRIRef s
  resolve_isIRI : ∀ base r, isIRI base → isIRIRef r → isIRI (resolve base r)

/-! ## Vocabulary IRIs used by the document (sections 1.4, 3.3, 5.1, 5.4) -/

/-- Section 1.4: namespace IRI of prefix `rdf`. -/
def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
/-- Section 1.4: namespace IRI of prefix `rdfs`. -/
def rdfsNs : String := "http://www.w3.org/2000/01/rdf-schema#"
/-- Section 1.4: namespace IRI of prefix `xsd`. -/
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"
/-- Section 3.3: `http://www.w3.org/1999/02/22-rdf-syntax-ns#langString`. -/
def rdfLangString : String := rdfNs ++ "langString"
/-- Section 5.4: `rdf:XMLLiteral`. -/
def rdfXMLLiteral : String := rdfNs ++ "XMLLiteral"
/-- Section 5.4: `rdf:HTML`. -/
def rdfHTML : String := rdfNs ++ "HTML"
/-- Section 3.3: simple literals have datatype IRI `xsd:string`. -/
def xsdString : String := xsdNs ++ "string"

/-- Section 1.4: abbreviating an IRI that starts with a namespace IRI by a prefix. -/
def abbreviate (ns : String) (local_ : String) : String := ns ++ local_

/-! ## 3.2 IRIs -/

/-- Section 3.2 "IRI equality": "Two IRIs are equal if and only if they are equivalent under
    Simple String Comparison according to section 5.1 of [RFC3987]. Further normalization
    MUST NOT be performed when comparing IRIs for equality."  Simple string comparison is
    equality of the code-point sequences, i.e. `=` on `String`. -/
def IriEq (a b : String) : Prop := a = b

instance (a b : String) : Decidable (IriEq a b) := inferInstanceAs (Decidable (a = b))

/-- Section 3.2: no normalisation: a differently spelled IRI is a different IRI. -/
theorem iriEq_no_normalisation : ¬ IriEq "http://example.com" "http://example.com/" := by decide

/-- Section 3.2 / RFC 3986: "IRIs ... MAY contain a fragment identifier".  The fragment is
    what follows the first `#`. -/
def splitFragment (s : String) : String × Option String :=
  let rec go : List Char → List Char → List Char × Option (List Char)
    | acc, [] => (acc.reverse, none)
    | acc, '#' :: rest => (acc.reverse, some rest)
    | acc, c :: rest => go (c :: acc) rest
  let r := go [] s.toList
  (String.ofList r.1, r.2.map String.ofList)

/-! ## 3.3 Literals -/

/-- Section 3.3: a literal "consists of two or three elements": a lexical form, a datatype
    IRI and (if and only if the datatype IRI is `rdf:langString`) a language tag. -/
structure Literal where
  lex : String
  dt : String
  lang : Option String
  deriving DecidableEq, Repr

/-- Section 3.3: "A literal is a language-tagged string if the third element is present." -/
def Literal.isLangTagged (l : Literal) : Prop := l.lang.isSome = true

/-- Section 3.3: "Simple literals are syntactic sugar for abstract syntax literals with the
    datatype IRI xsd:string." -/
def Literal.simple (lex : String) : Literal := ⟨lex, xsdString, none⟩

/-- Section 3.3: language-tagged strings "always" have datatype IRI `rdf:langString`. -/
def Literal.langString (lex tag : String) : Literal := ⟨lex, rdfLangString, some tag⟩

/-- ASCII lower-casing (BCP 47 tags are ASCII). -/
def lowerAscii (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- Section 3.3: "Lexical representations of language tags MAY be converted to lower case."
    (the permitted conversion applied to one literal). -/
def Literal.lowerLang (l : Literal) : Literal := { l with lang := l.lang.map lowerAscii }

/-- Section 3.3, first clause: the lexical form SHOULD be in NFC (a SHOULD, hence separate
    from well-formedness). -/
def Literal.LexNFC (P : Params) (l : Literal) : Prop := P.isNFC l.lex

/-- Section 3.3, well-formedness of the three elements: the datatype IRI is an IRI; "if and
    only if the datatype IRI is rdf:langString, a non-empty language tag ... MUST be
    well-formed according to section 2.2.9 of [BCP47]". -/
def Literal.Wf (P : Params) (l : Literal) : Prop :=
  P.isIRI l.dt ∧
  (l.dt = rdfLangString ↔ l.lang.isSome = true) ∧
  ∀ t, l.lang = some t → t ≠ "" ∧ P.isLangTag t

/-! ## 3.1 Triples: RDF terms, triples, graphs -/

/-- Section 3.1: "IRIs, literals and blank nodes are collectively known as RDF terms."
    `B` is the set of blank nodes, which section 3.4 leaves arbitrary. -/
inductive Term (B : Type) where
  | iri (s : String)
  | lit (l : Literal)
  | bnode (b : B)
  deriving DecidableEq

def Term.isIri {B : Type} : Term B → Prop | .iri _ => True | _ => False
def Term.isLit {B : Type} : Term B → Prop | .lit _ => True | _ => False
def Term.isBlank {B : Type} : Term B → Prop | .bnode _ => True | _ => False

instance {B : Type} (t : Term B) : Decidable t.isIri := by cases t <;> simp [Term.isIri] <;> infer_instance
instance {B : Type} (t : Term B) : Decidable t.isLit := by cases t <;> simp [Term.isLit] <;> infer_instance
instance {B : Type} (t : Term B) : Decidable t.isBlank := by cases t <;> simp [Term.isBlank] <;> infer_instance

/-- Section 3.1 (term level): an IRI term is a (RFC 3987) IRI, a literal is well-formed. -/
def Term.Wf {B : Type} (P : Params) : Term B → Prop
  | .iri s => P.isIRI s
  | .lit l => l.Wf P
  | .bnode _ => True

/-- Section 3.1: "IRIs, literals and blank nodes are distinct and distinguishable."
    (constructors of an inductive type are disjoint). -/
theorem term_distinct {B : Type} (s : String) (l : Literal) (b : B) :
    (Term.iri s : Term B) ≠ Term.lit l ∧ (Term.iri s : Term B) ≠ Term.bnode b ∧
      (Term.lit l : Term B) ≠ Term.bnode b :=
  ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩

/-- Section 3.1: the document's own example: `http://example.org/` as a string literal is
    neither equal to `http://example.org/` as an IRI nor to a blank node with the blank node
    identifier `http://example.org/` (blank nodes modelled by their identifier). -/
theorem section31_example :
    Term.lit (Literal.simple "http://example.org/") ≠ (Term.iri "http://example.org/" : Term String) ∧
    Term.lit (Literal.simple "http://example.org/") ≠ (Term.bnode "http://example.org/" : Term String) ∧
    (Term.iri "http://example.org/" : Term String) ≠ Term.bnode "http://example.org/" :=
  ⟨by decide, by decide, by decide⟩

/-- Section 3.1: a triple has a subject, a predicate and an object.  This type is the
    *generalized* RDF triple of section 7 (any term in any position); the RDF triple of
    section 3.1 is a `Triple` with `Triple.Wf`. -/
structure Triple (B : Type) where
  s : Term B
  p : Term B
  o : Term B
  deriving DecidableEq

/-- Section 3.1: "the subject, which is an IRI or a blank node; the predicate, which is an
    IRI; the object, which is an IRI, a literal or a blank node" (with all terms
    well-formed). -/
def Triple.Wf {B : Type} (P : Params) (t : Triple B) : Prop :=
  (t.s.isIri ∨ t.s.isBlank) ∧ t.p.isIri ∧ (t.o.isIri ∨ t.o.isLit ∨ t.o.isBlank) ∧
  t.s.Wf P ∧ t.p.Wf P ∧ t.o.Wf P

/-- Section 3 / 3.1: "An RDF graph is a set of RDF triples."  As a set of (possibly
    generalized) triples; `Graph.Wf` restricts to RDF triples. -/
abbrev Graph (B : Type) := Triple B → Prop

/-- Section 3: every member of the set is an RDF triple. -/
def Graph.Wf {B : Type} (P : Params) (G : Graph B) : Prop := ∀ t, G t → t.Wf P

/-- Section 3.1: "The set of nodes of an RDF graph is the set of subjects and objects of
    triples in the graph." -/
def Graph.nodes {B : Type} (G : Graph B) : Term B → Prop :=
  fun x => ∃ t, G t ∧ (x = t.s ∨ x = t.o)

/-- Section 3.1: a set of triples given by a list (for examples). -/
def Graph.ofList {B : Type} (l : List (Triple B)) : Graph B := fun t => t ∈ l

/-- Section 3.1: "It is possible for a predicate IRI to also occur as a node in the same
    graph." -/
theorem predicate_may_be_node :
    let e : Term String := .iri "http://example.org/p"
    let G := Graph.ofList [⟨e, e, e⟩]
    G.nodes e ∧ ∃ t, G t ∧ t.p = e := by
  intro e G
  exact ⟨⟨⟨e, e, e⟩, by simp [G, Graph.ofList], Or.inl rfl⟩, ⟨e, e, e⟩, by simp [G, Graph.ofList], rfl⟩

/-- Section 3.1: both subject and object positions give nodes. -/
theorem mem_nodes_s {B : Type} {G : Graph B} {t : Triple B} (h : G t) : G.nodes t.s := ⟨t, h, Or.inl rfl⟩
theorem mem_nodes_o {B : Type} {G : Graph B} {t : Triple B} (h : G t) : G.nodes t.o := ⟨t, h, Or.inr rfl⟩

/-! ## 3.4 Blank nodes -/

/-- Section 3.4: "Blank nodes are disjoint from IRIs and literals. Otherwise, the set of
    possible blank nodes is arbitrary."  `B` arbitrary; disjointness is `term_distinct`.
    Blank node *identifiers* are not part of the abstract syntax (the Note): they appear
    only in concrete syntaxes and are not modelled. -/
theorem blank_disjoint {B : Type} (b : B) (s : String) (l : Literal) :
    (Term.bnode b : Term B) ≠ Term.iri s ∧ (Term.bnode b : Term B) ≠ Term.lit l :=
  ⟨(by intro h; cases h), (by intro h; cases h)⟩

/-! ## 3.5 Replacing blank nodes with IRIs (Skolemization) -/

/-- Section 3.5: "systems MAY systematically replace some or all of the blank nodes in an
    RDF graph with IRIs": `σ` assigns the replacing IRI to each blank node (all blank nodes
    are replaced; replacing only some is `skolemTermSome`). -/
def skolemTerm {B : Type} (σ : B → String) : Term B → Term B
  | .bnode b => .iri (σ b)
  | x => x

/-- Section 3.5, replacement of only *some* blank nodes (those selected by `sel`). -/
def skolemTermSome {B : Type} (sel : B → Bool) (σ : B → String) : Term B → Term B
  | .bnode b => if sel b then .iri (σ b) else .bnode b
  | x => x

def skolemTriple {B : Type} (σ : B → String) (t : Triple B) : Triple B :=
  ⟨skolemTerm σ t.s, skolemTerm σ t.p, skolemTerm σ t.o⟩

/-- Section 3.5: the Skolemized graph. -/
def skolemize {B : Type} (σ : B → String) (G : Graph B) : Graph B :=
  fun t' => ∃ t, G t ∧ t' = skolemTriple σ t

/-- Section 3.5: "Systems wishing to do this SHOULD mint a new, globally unique IRI (a
    Skolem IRI) for each blank node so replaced": distinct blank nodes get distinct IRIs. -/
def SkolemInjective {B : Type} (σ : B → String) : Prop := ∀ a b, σ a = σ b → a = b

/-- Section 3.5: "provided that the Skolem IRIs do not occur anywhere else": no Skolem IRI
    occurs as a term of the graph (global uniqueness is approximated by the graph). -/
def SkolemFresh {B : Type} (σ : B → String) (G : Graph B) : Prop :=
  ∀ b t, G t → t.s ≠ .iri (σ b) ∧ t.p ≠ .iri (σ b) ∧ t.o ≠ .iri (σ b)

/-- Section 3.5: "This allows a system to map IRIs back to blank nodes if needed":
    `ρ` is the partial inverse of `σ`. -/
def deskolemTerm {B : Type} (ρ : String → Option B) : Term B → Term B
  | .iri s => match ρ s with | some b => .bnode b | none => .iri s
  | x => x

def deskolemize {B : Type} (ρ : String → Option B) (G : Graph B) : Graph B :=
  fun t' => ∃ t, G t ∧ t' = ⟨deskolemTerm ρ t.s, deskolemTerm ρ t.p, deskolemTerm ρ t.o⟩

/-- `ρ` inverts `σ` exactly on Skolem IRIs. -/
def IsInverse {B : Type} (σ : B → String) (ρ : String → Option B) : Prop :=
  (∀ b, ρ (σ b) = some b) ∧ ∀ s b, ρ s = some b → s = σ b

/-- Section 3.5: Skolemization removes all blank nodes. -/
theorem skolemize_no_blank {B : Type} (σ : B → String) (G : Graph B) :
    ∀ t, skolemize σ G t → ¬ t.s.isBlank ∧ ¬ t.p.isBlank ∧ ¬ t.o.isBlank := by
  intro t ⟨t0, _, h⟩
  subst h
  have key : ∀ x : Term B, ¬ (skolemTerm σ x).isBlank := by
    intro x; cases x <;> simp [skolemTerm, Term.isBlank]
  exact ⟨key _, key _, key _⟩

private theorem desk_skolem {B : Type} {σ : B → String} {ρ : String → Option B}
    (hρ : IsInverse σ ρ) (x : Term B) (hx : ∀ b, x ≠ .iri (σ b)) :
    deskolemTerm ρ (skolemTerm σ x) = x := by
  cases x with
  | iri s =>
    have : ρ s = none := by
      cases h : ρ s with
      | none => rfl
      | some b => exact absurd (by rw [hρ.2 s b h]) (hx b)
    simp [skolemTerm, deskolemTerm, this]
  | lit l => simp [skolemTerm, deskolemTerm]
  | bnode b => simp [skolemTerm, deskolemTerm, hρ.1 b]

/-- Section 3.5: "This transformation does not appreciably change the meaning of an RDF
    graph, provided that the Skolem IRIs do not occur anywhere else ... a system [can] map
    IRIs back to blank nodes".  The syntactic part, proved: with fresh Skolem IRIs and the
    inverse map, de-Skolemizing the Skolemized graph gives back the graph.  (The semantic
    claim about "meaning" needs RDF Semantics and is not modelled.) -/
theorem deskolemize_skolemize {B : Type} (σ : B → String) (ρ : String → Option B)
    (hρ : IsInverse σ ρ) (G : Graph B) (hf : SkolemFresh σ G) :
    deskolemize ρ (skolemize σ G) = G := by
  funext t'
  apply propext
  constructor
  · rintro ⟨t1, ⟨t0, h0, rfl⟩, rfl⟩
    have e : (⟨deskolemTerm ρ (skolemTerm σ t0.s), deskolemTerm ρ (skolemTerm σ t0.p),
        deskolemTerm ρ (skolemTerm σ t0.o)⟩ : Triple B) = t0 := by
      rw [desk_skolem hρ _ (fun b => (hf b t0 h0).1), desk_skolem hρ _ (fun b => (hf b t0 h0).2.1),
        desk_skolem hρ _ (fun b => (hf b t0 h0).2.2)]
    simpa [skolemTriple, e] using h0
  · intro h0
    refine ⟨skolemTriple σ t', ⟨t', h0, rfl⟩, ?_⟩
    simp only [skolemTriple]
    rw [desk_skolem hρ _ (fun b => (hf b t' h0).1), desk_skolem hρ _ (fun b => (hf b t' h0).2.1),
      desk_skolem hρ _ (fun b => (hf b t' h0).2.2)]

/-- Section 3.5: "an IRI that uses the HTTP or HTTPS scheme, or another scheme that has been
    specified to use well-known IRIs; and whose path component starts with
    /.well-known/genid/".  `schemes` are the schemes allowed to use well-known IRIs
    (HTTP and HTTPS for the document; the rest is delegated to RFC 5785).  The IRI-to-URI
    mapping of the note is not applied. -/
def isWellKnownGenid (schemes : List String) (iri : String) : Prop :=
  ∃ scheme auth rest : String,
    scheme ∈ schemes ∧
    (∀ c ∈ auth.toList, c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#') ∧
    iri = scheme ++ "://" ++ auth ++ "/.well-known/genid/" ++ rest

/-- Section 3.5 "recognizable Skolem IRIs": every Skolem IRI is a well-known genid IRI. -/
def SkolemWellKnown {B : Type} (schemes : List String) (σ : B → String) : Prop :=
  ∀ b, isWellKnownGenid schemes (σ b)

/-- Section 3.5, the document's example: `http://example.com/.well-known/genid/d26a2d0e98334696f4ad70a677abc1f6`
    is a recognizable Skolem IRI (authority `example.com`). -/
theorem genid_example :
    isWellKnownGenid ["http", "https"]
      "http://example.com/.well-known/genid/d26a2d0e98334696f4ad70a677abc1f6" :=
  ⟨"http", "example.com", "d26a2d0e98334696f4ad70a677abc1f6", by decide,
    by decide, by decide⟩

/-! ## 4 RDF Datasets -/

/-- Section 4: an RDF dataset comprises "exactly one default graph, being an RDF graph" and
    "zero or more named graphs. Each named graph is a pair consisting of an IRI or a blank
    node (the graph name), and an RDF graph."  `named n G` says `<n, G>` is a named graph.
    With generalized names (section 7) the name may be any term. -/
structure Dataset (B : Type) where
  default : Graph B
  named : Term B → Graph B → Prop

/-- Section 4: "Graph names are unique within an RDF dataset." -/
def Dataset.NamesUnique {B : Type} (D : Dataset B) : Prop :=
  ∀ n G G', D.named n G → D.named n G' → G = G'

/-- Section 4: well-formed dataset: default graph and named graphs are RDF graphs, names are
    IRIs or blank nodes, and names are unique.  ("The default graph ... MAY be empty":
    no condition.) -/
def Dataset.Wf {B : Type} (P : Params) (D : Dataset B) : Prop :=
  D.default.Wf P ∧ D.NamesUnique ∧
  ∀ n G, D.named n G → (n.isIri ∨ n.isBlank) ∧ n.Wf P ∧ G.Wf P

/-- Section 4, "Blank nodes can be shared between graphs in an RDF dataset": blank nodes are
    elements of one set `B`, so the same node may occur in several graphs
    (see `Comparison.dataset_not_iso_shared_blank`). -/
def Dataset.sharesBlank {B : Type} (D : Dataset B) (b : B) : Prop :=
  ∃ n G, D.named n G ∧ G.nodes (.bnode b) ∧ D.default.nodes (.bnode b)

/-- Nodes of a dataset: the nodes of the default graph, of the named graphs, and the graph
    names (our reading of "nodes" in section 4.1; the document does not define it). -/
def Dataset.nodes {B : Type} (D : Dataset B) : Term B → Prop :=
  fun x => D.default.nodes x ∨ ∃ n G, D.named n G ∧ (x = n ∨ G.nodes x)

/-- The triples of a dataset ("the triples in D"). -/
def Dataset.triples {B : Type} (D : Dataset B) : Triple B → Prop :=
  fun t => D.default t ∨ ∃ n G, D.named n G ∧ G t

/-- The graphs of a dataset (default graph and the graphs of named graphs). -/
def Dataset.graphs {B : Type} (D : Dataset B) : Graph B → Prop :=
  fun G => G = D.default ∨ ∃ n, D.named n G

/-- Section 4.2 (non-normative): "If an RDF dataset is returned and the consumer is expecting
    an RDF graph, the consumer is expected to use the RDF dataset's default graph." -/
def Dataset.asGraph {B : Type} (D : Dataset B) : Graph B := D.default

/-- A dataset with only a default graph. -/
def Dataset.ofGraph {B : Type} (G : Graph B) : Dataset B := ⟨G, fun _ _ => False⟩

theorem asGraph_ofGraph {B : Type} (G : Graph B) : (Dataset.ofGraph G).asGraph = G := rfl

/-! ## 1.7 Equivalence, entailment and inconsistency (non-normative; semantics delegated) -/

/-- Section 1.7: the entailment relation is the subject of RDF 1.1 Semantics; here a
    parameter.  "An RDF graph A entails another RDF graph B if every possible arrangement of
    the world that makes A true also makes B true." -/
structure Entailment (B : Type) where
  entails : Graph B → Graph B → Prop
  /-- Section 1.7: "An RDF graph is inconsistent if ... there is no possible arrangement of
      the world that would make the expression true." -/
  inconsistent : Graph B → Prop

/-- Section 1.7: "A is equivalent to B if and only if A entails B and B entails A." -/
def Entailment.Equivalent {B : Type} (E : Entailment B) (A B' : Graph B) : Prop :=
  E.entails A B' ∧ E.entails B' A

/-! ## 6 Fragment identifiers (non-normative) -/

/-- Section 6: "In RDF-bearing representations of a primary resource `<foo>`, the secondary
    resource identified by a fragment `bar` is the resource denoted by the full IRI
    `<foo#bar>` in the RDF graph." -/
def secondaryResourceIri (primary fragment : String) : String := primary ++ "#" ++ fragment

theorem secondary_fragment_roundtrip :
    splitFragment (secondaryResourceIri "http://example.org/foo" "bar") =
      ("http://example.org/foo", some "bar") := by decide

/-! ## 7 Generalized RDF triples, graphs and datasets (non-normative) -/

/-- Section 7: "A generalized RDF triple is a triple having a subject, a predicate, and
    object, where each can be an IRI, a blank node or a literal.  A generalized RDF graph is
    a set of generalized RDF triples."  These are `Triple B` and `Graph B` themselves. -/
abbrev GeneralizedTriple (B : Type) := Triple B
abbrev GeneralizedGraph (B : Type) := Graph B

/-- Section 7: "A generalized RDF dataset comprises a distinguished generalized RDF graph,
    and zero or more pairs each associating an IRI, a blank node or a literal to a
    generalized RDF graph." -/
abbrev GeneralizedDataset (B : Type) := Dataset B

/- Section 7: "Generalized RDF triples, graphs, and datasets differ from normative RDF
   triples, graphs, and datasets only by allowing IRIs, blank nodes and literals to appear in
   any position, i.e., as subject, predicate, object or graph names."  Here the generalized
   notions are the unrestricted types `Triple`, `Graph`, `Dataset`; the normative notions are
   the subtypes cut out by `Triple.Wf`, `Graph.Wf`, `Dataset.Wf`.  Nothing further to state. -/

end Owl2Verify.SemWeb.Full.RdfConcepts
