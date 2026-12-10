import Owl2Verify.SemWeb.Full.RdfConcepts.Syntax
import Owl2Verify.SemWeb.Full.RdfConcepts.Datatypes
import Owl2Verify.SemWeb.Full.RdfConcepts.Comparison

/-!
  Owl2Verify.SemWeb.Full.RdfConcepts

  Complete Lean translation of "RDF 1.1 Concepts and Abstract Syntax" (W3C Recommendation
  25 February 2014).  The module imports the three parts:
  * `Syntax`     : sections 1.7, 3.1-3.5, 4, 4.2, 6, 7 (terms, triples, graphs, datasets,
                   Skolemization, generalized notions);
  * `Datatypes`  : sections 3.3 (literal value, term equality) and 5 (datatypes, XSD table,
                   rdf:HTML, rdf:XMLLiteral, recognized datatype IRIs);
  * `Comparison` : sections 3.6 and 4.1 (graph and dataset isomorphism).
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
