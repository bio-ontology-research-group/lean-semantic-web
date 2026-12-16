import Owl2Verify.SemWeb.Full.RdfConcepts.Syntax
import Owl2Verify.SemWeb.Full.RdfConcepts.Datatypes
import Owl2Verify.SemWeb.Full.RdfConcepts.Comparison
import Owl2Verify.SemWeb.Full.RdfConcepts.Abnf
import Owl2Verify.SemWeb.Full.RdfConcepts.LangTag
import Owl2Verify.SemWeb.Full.RdfConcepts.Iri

/-!
  Owl2Verify.SemWeb.Full.RdfConcepts

  Complete Lean translation of "RDF 1.1 Concepts and Abstract Syntax" (W3C Recommendation
  25 February 2014).  The module imports the three parts:
  * `Syntax`     : sections 1.7, 3.1-3.5, 4, 4.2, 6, 7 (terms, triples, graphs, datasets,
                   Skolemization, generalized notions);
  * `Datatypes`  : sections 3.3 (literal value, term equality) and 5 (datatypes, XSD table,
                   rdf:HTML, rdf:XMLLiteral, recognized datatype IRIs);
  * `Comparison` : sections 3.6 and 4.1 (graph and dataset isomorphism);
  * `Abnf`       : a total grammar recogniser used for the delegated grammars;
  * `LangTag`    : BCP 47 (RFC 5646) well-formedness, for section 3.3;
  * `Iri`        : RFC 3987 IRI grammar and IRI-to-URI mapping, RFC 3986 resolution, the
                   section 3.2 normalization advice, 1.4 prefixes, 3.5 well-known IRIs, 6.
  This file adds checks of the well-formedness conditions and of the Skolemization
  statement on a concrete instance.  Coverage table: `audit/semweb/coverage/rdf-concepts.md`.
-/

namespace Owl2Verify.SemWeb.Full.RdfConcepts

/-! ## Checks of the well-formedness conditions (sections 3.1, 3.3, 4) -/

/-- Section 3.1: "the subject ... is an IRI or a blank node": a literal subject is not an RDF
    triple (it is a generalized triple, section 7). -/
theorem literal_subject_not_wf {B : Type} (P : Params) (l : Literal) (p o : Term B) :
    ¬ Triple.Wf P ⟨.lit l, p, o⟩ := by
  rintro ⟨h, _⟩
  simp [Term.isIri, Term.isBlank] at h

/-- Section 3.1: "the predicate, which is an IRI": a blank-node predicate is not allowed. -/
theorem bnode_predicate_not_wf {B : Type} (P : Params) (s o : Term B) (b : B) :
    ¬ Triple.Wf P ⟨s, .bnode b, o⟩ := by
  rintro ⟨_, h, _⟩; exact h

/-- Section 3.1: "the object, which is an IRI, a literal or a blank node": every term may be
    an object (position condition only). -/
theorem object_any_term {B : Type} (o : Term B) : o.isIri ∨ o.isLit ∨ o.isBlank := by
  cases o <;> simp [Term.isIri, Term.isLit, Term.isBlank]

/-- Section 3.3: a language-tagged literal needs datatype `rdf:langString` and a non-empty
    tag, and a literal with datatype `rdf:langString` needs a tag. -/
theorem langString_needs_tag (P : Params) (lex : String) :
    ¬ Literal.Wf P ⟨lex, rdfLangString, none⟩ := by
  rintro ⟨_, h, _⟩
  have := h.mp rfl
  simp at this

theorem lang_tag_needs_langString (P : Params) (lex : String) (t : String)
    (h : xsdString ≠ rdfLangString) : ¬ Literal.Wf P ⟨lex, xsdString, some t⟩ := by
  rintro ⟨_, h2, _⟩
  exact h (h2.mpr rfl)

theorem lang_tag_nonempty (P : Params) (lex : String) : ¬ Literal.Wf P ⟨lex, rdfLangString, some ""⟩ := by
  rintro ⟨_, _, h⟩
  exact (h "" rfl).1 rfl

/-- A toy instance of `Params` (everything accepted), showing the parameter structure is
    inhabited: the hypotheses on parameters are consistent.  It is *not* a model of RFC 3987. -/
def toyParams : Params where
  isIRI _ := True
  isIRIRef _ := True
  isLangTag _ := True
  isNFC _ := True
  resolve _ r := r
  iri_isRef _ _ := trivial
  resolve_isIRI _ _ _ _ := trivial

/-- With the toy parameters, the simple literal and the language-tagged literal are
    well-formed, and so is a triple with IRI subject, IRI predicate and literal object. -/
theorem wf_examples :
    (Literal.simple "x").Wf toyParams ∧ (Literal.langString "chat" "fr").Wf toyParams ∧
    Triple.Wf toyParams (⟨.iri "s", .iri "p", .lit (Literal.simple "x")⟩ : Triple Nat) := by
  refine ⟨⟨trivial, ?_, ?_⟩, ⟨trivial, ?_, ?_⟩, ?_⟩
  · simp [Literal.simple, xsdString, rdfLangString, rdfNs, xsdNs]
  · simp [Literal.simple]
  · simp [Literal.langString]
  · intro t ht
    simp [Literal.langString] at ht
    subst ht; exact ⟨by decide, trivial⟩
  · refine ⟨Or.inl trivial, trivial, Or.inr (Or.inl trivial), trivial, trivial, ?_⟩
    refine ⟨trivial, ?_, ?_⟩
    · simp [Literal.simple, xsdString, rdfLangString, rdfNs, xsdNs]
    · simp [Literal.simple]

/-- Section 4: a dataset with unique graph names whose graphs are RDF graphs is well formed;
    two named graphs with the same name but different graphs are not. -/
theorem dataset_names_unique_example :
    let g1 : Graph Nat := Graph.ofList [⟨.iri "s", .iri "p", .iri "o"⟩]
    let g2 : Graph Nat := Graph.ofList []
    let bad : Dataset Nat := ⟨g1, fun n G => n = .iri "n" ∧ (G = g1 ∨ G = g2)⟩
    ¬ bad.NamesUnique := by
  intro g1 g2 bad h
  have := h (.iri "n") g1 g2 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  have h2 := congrFun this ⟨.iri "s", .iri "p", .iri "o"⟩
  simp [g1, g2, Graph.ofList] at h2

/-! ## Delegated grammars and the parameter record (sections 3.2, 3.3) -/

/-- Section 3.3: `Params.isLangTag` is BCP 47 section 2.2.9 well-formedness when it agrees
    with the transcribed ABNF of RFC 5646 section 2.1. -/
def Params.LangFaithful (P : Params) : Prop := ∀ s, P.isLangTag s ↔ LangTag.wellFormed s = true

/-- A parameter record that is faithful to every delegated specification that is transcribed
    (RFC 3987, RFC 3986 resolution, BCP 47); only NFC remains a free parameter. -/
def Params.Faithful (P : Params) : Prop := P.IriFaithful ∧ P.LangFaithful

/-- Section 3.3, with faithful parameters: `"chat"@fr` is well-formed exactly when its datatype
    IRI is an IRI (it is), and `"chat"@en US` (a space in the tag) is not well-formed. -/
theorem lang_wf_faithful (P : Params) (hP : P.Faithful) :
    (Literal.langString "chat" "fr").Wf P ∧ ¬ (Literal.langString "chat" "en US").Wf P := by
  obtain ⟨⟨hi, _, _⟩, hl⟩ := hP
  refine ⟨⟨(hi _).mpr (by decide +kernel), ?_, ?_⟩, ?_⟩
  · simp [Literal.langString]
  · intro t ht
    simp only [Literal.langString, Option.some.injEq] at ht
    subst ht
    exact ⟨by decide, (hl _).mpr (by decide +kernel)⟩
  · rintro ⟨_, _, h⟩
    exact absurd ((hl _).mp (h "en US" rfl).2) (by decide +kernel)

/-! ## Sections 1.5 and 3.6: sets of triples and term identity -/

/-- Section 1.5 (non-normative): "Since RDF graphs are defined as mathematical sets, adding or
    removing triples from an RDF graph yields a different RDF graph." -/
theorem adding_triple_changes_graph {B : Type} (G : Graph B) (t : Triple B) (h : ¬ G t) :
    (fun x => G x ∨ x = t) ≠ G := by
  intro e
  exact h ((congrFun e t) ▸ Or.inr rfl)

/-- Section 3.6 "See also: IRI equality, literal term equality": the node identity used by
    `Graph.Iso` (equality of `Term`) is IRI equality on IRIs and literal term equality on
    literals. -/
theorem term_identity {B : Type} (a b : String) (l l' : Literal) :
    ((Term.iri a : Term B) = Term.iri b ↔ IriEq a b) ∧
    ((Term.lit l : Term B) = Term.lit l' ↔ l.TermEq l') := by
  refine ⟨⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩, ?_⟩
  rw [Literal.termEq_iff]
  exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-! ## Section 3.3: ill-typed literals are not syntactically ill-formed -/

/-- Section 3.3: an ill-typed literal "produces a semantic inconsistency but is not
    syntactically ill-formed.  Implementations MUST accept ill-typed literals and produce RDF
    graphs from them."  The abstract-syntax half: `"abc"^^xsd:integer` is ill-typed for a
    processor recognizing xsd:integer, yet the triple carrying it is an RDF triple (with any
    parameters accepting the IRIs used).  Implementation behaviour (accepting, warning) is not
    modelled. -/
theorem illTyped_triple_wf (P : Params) (hi : ∀ s, P.isIRI s) :
    IllTyped concreteMap ⟨"abc", XsdType.integer.iri, none⟩ ∧
    Triple.Wf P (⟨.iri "http://example.org/s", .iri "http://example.org/p",
      .lit ⟨"abc", XsdType.integer.iri, none⟩⟩ : Triple Nat) := by
  refine ⟨illTyped_examples.1, Or.inl trivial, trivial, Or.inr (Or.inl trivial), hi _, hi _, ?_⟩
  refine ⟨hi _, ?_, fun t ht => by cases ht⟩
  simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
  decide

/-- Sections 3.3 and 5.4: what a processor does with a document.  The concrete syntaxes belong
    to other specifications: `reads i G` says that the input `i` encodes the graph `G`
    (a parameter), `produce i` is the graph the processor produces, or `none` if it rejects
    the input.  A processor accepts the inputs whose graphs satisfy `Q` when it produces
    the graph for every input that encodes a well-formed RDF graph in `Q`. -/
def AcceptsGraphsSuchThat {I B : Type} (P : Params) (reads : I → Graph B → Prop)
    (produce : I → Option (Graph B)) (Q : Graph B → Prop) : Prop :=
  ∀ i G, reads i G → G.Wf P → Q G → produce i = some G

/-- A graph has a triple whose object is an ill-typed literal (with respect to `R`). -/
def HasIllTypedLiteral {B : Type} (R : RecognizedMap) (G : Graph B) : Prop :=
  ∃ t, G t ∧ ∃ l, t.o = Term.lit l ∧ IllTyped R l

/-- A graph has a triple whose object is a literal typed with an unrecognized datatype IRI. -/
def HasUnrecognizedLiteral {B : Type} (R : RecognizedMap) (G : Graph B) : Prop :=
  ∃ t, G t ∧ ∃ l, t.o = Term.lit l ∧ ValueUndefined R l

/-- Section 3.3: "Implementations MUST accept ill-typed literals and produce RDF graphs from
    them."  ("MAY produce warnings" places no obligation on `produce`.) -/
def AcceptsIllTyped {I B : Type} (P : Params) (R : RecognizedMap) (reads : I → Graph B → Prop)
    (produce : I → Option (Graph B)) : Prop :=
  AcceptsGraphsSuchThat P reads produce (HasIllTypedLiteral R)

/-- Section 5.4: "Applications MAY give a warning message if they are unable to determine the
    referent of an IRI used in a typed literal, but they SHOULD NOT reject such RDF as either
    a syntactic or semantic error." -/
def DoesNotRejectUnrecognized {I B : Type} (P : Params) (R : RecognizedMap)
    (reads : I → Graph B → Prop) (produce : I → Option (Graph B)) : Prop :=
  AcceptsGraphsSuchThat P reads produce (HasUnrecognizedLiteral R)

/-- The processor that reads the input as the graph itself and rejects nothing accepts ill-typed
    literals, and the document's ill-typed example is an input it handles. -/
theorem acceptsIllTyped_identity (P : Params) (R : RecognizedMap) :
    AcceptsIllTyped (I := Graph Nat) P R (fun i G => i = G) (fun i => some i) := by
  intro i G h _ _
  rw [h]

theorem doesNotReject_identity (P : Params) (R : RecognizedMap) :
    DoesNotRejectUnrecognized (I := Graph Nat) P R (fun i G => i = G) (fun i => some i) := by
  intro i G h _ _
  rw [h]

/-- A processor that rejects the ill-typed example does not accept ill-typed literals. -/
theorem rejecting_processor_not_acceptsIllTyped (P : Params) (hi : ∀ s, P.isIRI s) :
    ¬ AcceptsIllTyped (I := Unit) (B := Nat) P concreteMap
      (fun _ G => G = Graph.ofList [⟨.iri "http://example.org/s", .iri "http://example.org/p",
        .lit ⟨"abc", XsdType.integer.iri, none⟩⟩]) (fun _ => none) := by
  intro h
  have hw := (illTyped_triple_wf P hi).2
  have := h () _ rfl (by intro t ht; simp only [Graph.ofList, List.mem_singleton] at ht; subst ht; exact hw)
    ⟨⟨.iri "http://example.org/s", .iri "http://example.org/p",
        .lit ⟨"abc", XsdType.integer.iri, none⟩⟩, by simp [Graph.ofList],
      ⟨"abc", XsdType.integer.iri, none⟩, rfl, illTyped_examples.1⟩
  cases this

/-! ## Section 5.1: the recommended datatypes -/

/-- Section 5.1: "The XML Schema built-in types listed in the following table are the
    RDF-compatible XSD types. Their use is RECOMMENDED": a datatype IRI is recommended iff it is
    the IRI of a row of the table `xsdTable`. -/
def IsRecommendedDatatype (iri : String) : Bool := XsdType.all.any (fun t => t.iri == iri)

/-- The recommended datatypes are exactly the 39 table IRIs, and the discouraged types of
    section 5.1 (`QName`, ...) are not among them. -/
theorem recommended_datatypes :
    XsdType.all.length = 39 ∧ IsRecommendedDatatype XsdType.integer.iri = true ∧
    IsRecommendedDatatype "http://www.w3.org/2001/XMLSchema#QName" = false ∧
    IsRecommendedDatatype "http://www.w3.org/2001/XMLSchema#ID" = false := by
  and_intros <;> decide +kernel

/-! ## Skolemization on a concrete instance (section 3.5) -/

/-- Skolem IRIs for the two blank nodes `true`/`false`, as recognizable well-known IRIs. -/
def skT : Bool → String
  | true => "http://example.com/.well-known/genid/t"
  | false => "http://example.com/.well-known/genid/f"

def skInv : String → Option Bool := fun s =>
  if s = skT true then some true else if s = skT false then some false else none

theorem skInv_isInverse : IsInverse skT skInv := by
  refine ⟨?_, ?_⟩
  · intro b; cases b <;> decide
  · intro s b h
    unfold skInv at h
    split at h
    · cases h; assumption
    · split at h
      · cases h; assumption
      · cases h

theorem skT_injective : SkolemInjective skT := by
  intro a b h; cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

theorem skT_wellKnown : SkolemWellKnown ["http", "https"] skT := by
  intro b
  cases b
  · exact ⟨"http", "example.com", "f", by decide, by decide, by decide⟩
  · exact ⟨"http", "example.com", "t", by decide, by decide, by decide⟩

/-- The graph `_:t <p> _:f` is Skolemized and de-Skolemized back to itself. -/
theorem skolem_roundtrip_example :
    let G : Graph Bool := Graph.ofList [⟨.bnode true, .iri "http://example.org/p", .bnode false⟩]
    deskolemize skInv (skolemize skT G) = G := by
  intro G
  apply deskolemize_skolemize skT skInv skInv_isInverse
  intro b t ht
  have : t = ⟨.bnode true, .iri "http://example.org/p", .bnode false⟩ := by simpa [G, Graph.ofList] using ht
  subst this
  cases b <;> simp [skT] <;> decide

end Owl2Verify.SemWeb.Full.RdfConcepts
