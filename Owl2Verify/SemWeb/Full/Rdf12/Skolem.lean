import Owl2Verify.SemWeb.Full.Rdf12.Interpolation

/-!
  Owl2Verify.SemWeb.Full.Rdf12.Skolem

  RDF 1.2 Semantics 6, third property: "For any graph H, if sk(G) simply entails H then there is a
  graph H' such that G entails H' and H=sk(H')."  Read with the skolemisation of Concepts
  Appendix B (`Graph.skolem`: every blank node is replaced by an IRI), the property is false for
  an H that contains a blank node; the proof in Appendix B ("and H=sk(ks(H))") needs H to share no
  blank node with G.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12

theorem Term.skolem_ne_bnode (sk : BNode → Iri) (t : Term) (b : BNode) : t.skolem sk ≠ .bnode b := by
  cases t <;> simp [Term.skolem]

/-- Semantics 6, third property, as written: a counterexample.  `G = {_:0 ex:p ex:c}`, `sk` sends
every blank node to `ex:s`, `H = {_:1 ex:p ex:c}`; `sk(G)` entails `H`, but no `H'` has
`sk(H') = H`, since a skolemised graph has no blank node. -/
theorem skolem_property3_fails :
    ∃ (G H : Graph) (sk : BNode → Iri),
      SimpleEntails (G.skolem sk) H ∧ ¬ ∃ H', SimpleEntails G H' ∧ H = H'.skolem sk := by
  let sk : BNode → Iri := fun _ => ⟨"http://example.org/s"⟩
  let G : Graph := fun t => t = ⟨.bnode ⟨0⟩, exI "p", exI "c"⟩
  let H : Graph := fun t => t = ⟨.bnode ⟨1⟩, exI "p", exI "c"⟩
  refine ⟨G, H, sk, ?_, ?_⟩
  · have hH : H.PredBnodeFree := by
      intro t ht
      subst ht
      simp [Triple.PredBnodeFree, Term.PredBnodeFree, exI]
    have heq : G.skolem sk = H.image (Triple.inst (fun b => if b = ⟨1⟩ then some (.iri ⟨"http://example.org/s"⟩) else none)) := by
      funext t
      apply propext
      constructor
      · rintro ⟨t0, ht0, rfl⟩
        subst ht0
        exact ⟨⟨.bnode ⟨1⟩, exI "p", exI "c"⟩, rfl, by simp [Triple.skolem, Triple.inst, Term.skolem, Term.inst, exI, sk]⟩
      · rintro ⟨t0, ht0, rfl⟩
        subst ht0
        exact ⟨⟨.bnode ⟨0⟩, exI "p", exI "c"⟩, rfl, by simp [Triple.skolem, Triple.inst, Term.skolem, Term.inst, exI, sk]⟩
    rw [heq]
    exact instance_entails hH _
  · rintro ⟨H', -, hHH'⟩
    have h1 : H ⟨.bnode ⟨1⟩, exI "p", exI "c"⟩ := rfl
    rw [hHH'] at h1
    obtain ⟨t0, -, ht0⟩ := h1
    have := congrArg Triple.s ht0
    simp only [Triple.skolem] at this
    exact Term.skolem_ne_bnode sk _ _ this.symm

end Owl2Verify.SemWeb.Full.Rdf12
