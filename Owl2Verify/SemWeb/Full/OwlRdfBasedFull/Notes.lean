/-
  Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Notes

  Section 3.2, Note: "The use of the IRI owl:DataRange has been deprecated as of OWL 2. The IRI
  rdfs:Datatype SHOULD be used instead."  Stated as a predicate on graphs: the deprecated IRI
  occurs in no triple of the graph.
-/
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Vocab

namespace Owl2Verify.SemWeb.Full.OwlRdfBasedFull

/-- A graph that follows the recommendation of Section 3.2: owl:DataRange occurs in no triple. -/
def AvoidsDataRange (G : Graph) : Prop :=
  ∀ t, G t → t.s ≠ .iri (owl .DataRange) ∧ t.p ≠ .iri (owl .DataRange) ∧
    t.o ≠ .iri (owl .DataRange)

/-- A datatype declared with rdfs:Datatype follows the recommendation; the same declaration with
owl:DataRange does not. -/
theorem avoidsDataRange_examples :
    AvoidsDataRange (Graph.ofList [tr (.ex 0) (rdf .type) (rdfs .Datatype)]) ∧
    ¬ AvoidsDataRange (Graph.ofList [tr (.ex 0) (rdf .type) (owl .DataRange)]) := by
  constructor
  · intro t ht
    simp only [Graph.ofList, List.mem_singleton] at ht
    subst ht
    simp [tr]
  · intro h
    have := (h (tr (.ex 0) (rdf .type) (owl .DataRange)) (by simp [Graph.ofList])).2.2
    simp [tr] at this

end Owl2Verify.SemWeb.Full.OwlRdfBasedFull
