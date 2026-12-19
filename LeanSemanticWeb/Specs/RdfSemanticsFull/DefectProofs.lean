import LeanSemanticWeb.Specs.RdfSemanticsFull

/-!
# RDF 1.1 Semantics: defect statements (batch d8, entries NRDF-10 and NRDF-12)

These two entries are filed under `RdfConcepts` in the audit but concern RDF 1.1 Semantics
(Section 8.1.1 and Appendix A), whose translation is the module `RdfSemanticsFull`.
-/

namespace LeanSemanticWeb.Specs.RdfSemanticsFull.DefectProofs

open LeanSemanticWeb.Specs.RdfSemanticsFull

/-- NRDF-12, Section 8.1.1: read literally, "recognizing {xsd:integer}" means a set D that
contains xsd:integer and nothing else. Section 8 requires an RDF interpretation recognizing D to
have `rdf:langString` and `xsd:string` in D, so no RDF interpretation recognizes that D: the
empty graph is unsatisfiable (recognizing D) for every datatype theory. Uses only the module's
`RdfInterp` and `RdfSatisfiable`. -/
theorem nrdf_12_no_interpretation_recognizing_integer (T : DatatypeTheory) :
    ¬ RdfSatisfiable T (fun a => a = Iri.xsdInteger) emptyGraph := by
  rintro ⟨I, _⟩
  have h : Iri.langString = Iri.xsdInteger := I.rec_lang
  exact absurd h (by decide)

/-- NRDF-12, Section 8.1: as a consequence, "S RDF entails E recognizing {xsd:integer}" holds for
every pair of graphs S and E (the quantification "every RDF interpretation recognizing D" is
empty), so the printed example `RDF entails recognizing { xsd:integer }` is true for a trivial
reason and so is its negation for any other pair. Uses only the module's `RdfEntails`. -/
theorem nrdf_12_literal_reading_entails_everything (T : DatatypeTheory) (S E : Graph) :
    RdfEntails T (fun a => a = Iri.xsdInteger) S E := by
  intro I
  exact absurd I.rec_lang (by decide)

/-- Reading helper for NRDF-10 (defined here, not part of the module): one application of the
pattern of rdfD1 (Section 8.1.1 / Appendix A) with the introduced blank node chosen by `alloc`
from the premise triple. It is the first conclusion `xxx aaa _:nnn` of
"xxx aaa "sss"^^ddd" for ddd in D, with the side conditions of the module's `LegalClosure.rdfD1a`
(well-formed literal, datatype in `D_rdf`, the result is an RDF triple). -/
def D1Conclusion (alloc : Triple → Nat) (S : Graph) (t : Triple) : Prop :=
  ∃ (x a : Term) (l : Literal), S ⟨x, a, .lit l⟩ ∧ l.WF ∧ D_rdf l.dt ∧
    Triple.IsRdf ⟨x, a, .bnode (alloc ⟨x, a, .lit l⟩)⟩ ∧
    t = ⟨x, a, .bnode (alloc ⟨x, a, .lit l⟩)⟩

/-- The blank node of a literal, as in the module's `LegalClosure` (reading P: "allocated to the
literal", the node depends only on the literal; here: numbered by the lexical form's length). -/
def perLiteral (t : Triple) : Nat :=
  match t.o with
  | .lit l => l.lex.length
  | _ => 0

/-- NRDF-10, Appendix A rdfD1: the text of rdfD1 says "_:nnn" without saying whether the node is
fresh for every application or shared by all uses of the same literal. On the first example of
Appendix A (`appA_S1`), reading P (one node per literal; the module's `LegalClosure`) gives the
two triples `ex:a ex:p _:n` and `ex:b ex:q _:n` with the same `_:n`, which is what the example
needs; reading F (a node fresh for every application: `alloc` injective on premise triples) gives
two different nodes, so no common `_:n` is produced. Both are instances of the rule as printed.
The two readings are the parameter `alloc` of the helper `D1Conclusion`. -/
theorem nrdf_10_rdfD1_freshness :
    -- reading P: a shared node
    (∃ n, D1Conclusion perLiteral (ofList appA_S1) ⟨exT "ex:a", exT "ex:p", .bnode n⟩ ∧
          D1Conclusion perLiteral (ofList appA_S1) ⟨exT "ex:b", exT "ex:q", .bnode n⟩) ∧
    -- reading F: for every injective allocation no shared node
    (∀ alloc : Triple → Nat, (∀ t t', alloc t = alloc t' → t = t') →
      ∀ n, ¬ (D1Conclusion alloc (ofList appA_S1) ⟨exT "ex:a", exT "ex:p", .bnode n⟩ ∧
              D1Conclusion alloc (ofList appA_S1) ⟨exT "ex:b", exT "ex:q", .bnode n⟩)) := by
  constructor
  · have hwf : (Literal.typed "string" .xsdString).WF := show Iri.xsdString ≠ .langString by decide
    refine ⟨perLiteral ⟨exT "ex:a", exT "ex:p", litT "string" .xsdString⟩, ?_, ?_⟩
    · exact ⟨exT "ex:a", exT "ex:p", .typed "string" .xsdString, by simp [ofList, appA_S1, litT],
        hwf, Or.inr rfl, ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩, rfl⟩
    · refine ⟨exT "ex:b", exT "ex:q", .typed "string" .xsdString, by simp [ofList, appA_S1, litT],
        hwf, Or.inr rfl, ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩, ?_⟩
      rfl
  · rintro alloc hinj n ⟨⟨x, a, l, hS, _, _, _, ht⟩, ⟨x', a', l', hS', _, _, _, ht'⟩⟩
    simp only [Triple.mk.injEq, Term.bnode.injEq] at ht ht'
    obtain ⟨rfl, rfl, hn⟩ := ht
    obtain ⟨hx, ha, hn'⟩ := ht'
    simp only [ofList, appA_S1, List.mem_cons, List.not_mem_nil, or_false, Triple.mk.injEq] at hS hS'
    have e1 : l = .typed "string" .xsdString := by
      rcases hS with ⟨_, _, h⟩ | ⟨h1, _, _⟩
      · simpa [litT] using h
      · exact absurd h1 (by simp [exT])
    subst hx ha
    have e2 : l' = .typed "string" .xsdString := by
      rcases hS' with ⟨h1, _, _⟩ | ⟨_, _, h⟩
      · exact absurd h1 (by simp [exT])
      · simpa [litT] using h
    subst e1 e2
    have := hinj _ _ (hn.symm.trans hn')
    simp [exT] at this

end LeanSemanticWeb.Specs.RdfSemanticsFull.DefectProofs
