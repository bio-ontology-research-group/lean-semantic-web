import Owl2Verify.SemWeb.Full.ProvDc.Vocab
import Owl2Verify.SemWeb.Full.ProvDc.Direct
import Owl2Verify.SemWeb.Full.ProvDc.Complex
import Owl2Verify.SemWeb.Full.ProvDc.Checks

/-!
  Owl2Verify.SemWeb.Full.ProvDc

  Dublin Core to PROV Mapping (PROV-DC), W3C Working Group Note 30 April 2013, with the two
  mapping files it references (prov-dc-directmappings.ttl, prov-dc-refinements.ttl).
  Coverage: `audit/semweb/coverage/prov-dc.md`.

  Parts: `Vocab` (terms, Tables 1-10, Example 1, the mapping files), `Direct` (RDF graphs,
  semantics of the direct mappings, OWL 2 RL closure and its soundness), `Complex` (the CONSTRUCT
  queries of Sections 3.3-3.4, a CONSTRUCT interpreter, cleanup, the inverse mapping of 3.6),
  `Checks` (validation against the statements of the Note).
-/

namespace Owl2Verify.SemWeb.Full.ProvDc

/-- Entry point: on Example 1, the direct mappings entail two generation times for the document
(Section 3.1), and the complex mappings agree with the direct mappings on attribution. -/
theorem main_example1 :
    objectsOf (directClosure [] 2 example1Graph) doc (.iri (.prov .generatedAtTime)) =
      [.lit "2012-02-28" none, .lit "2012-02-29" none] ∧
    objectsOf (runAll [qCreator, qPublisher] example1Graph) doc (.iri (.prov .wasAttributedTo)) =
      objectsOf (directClosure [] 2 example1Graph) doc (.iri (.prov .wasAttributedTo)) :=
  ⟨example1_two_generation_times, example1_complex_agrees_with_direct⟩

/-- Entry point: the published direct-mapping file differs from Tables 4-8 of the Note in three
statements (dct:dateCopyrighted misspelt, dct:references missing, owl:subClassOf for Table 7). -/
theorem main_file_vs_tables :
    (directMappings.filter (· ∉ directMappingsTtl)).length = 3 := by
  rw [tables_minus_file]; rfl

end Owl2Verify.SemWeb.Full.ProvDc
