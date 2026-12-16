import Owl2Verify.SemWeb.Full.DcTerms.CompareChecks
import Owl2Verify.SemWeb.Full.DcTerms.DcChecks
import Owl2Verify.SemWeb.Full.DcTerms.Foaf
import Owl2Verify.SemWeb.Full.DcTerms.Gaps

/-!
  Owl2Verify.SemWeb.Full.DcTerms
  DCMI Metadata Terms (DCMI Recommendation, 2020-01-20), the parts of the DCMI Abstract Model
  (2007-06-04) it relies on, and FOAF Vocabulary Specification 0.99 (2014-01-14).
  Coverage: audit/semweb/coverage/dc-terms.md.

  Parts:
  * `Iris`, `Core`: IRIs as numbers, prefixes, triples, term records.
  * `HtmlProps`, `HtmlOther`: every term of Sections 2-8 of the HTML page, as data.
  * `SchemaTerms1/2`, `SchemaOther`: the published 2020-01-20 RDF schemas, and the
    `rdfs:subPropertyOf` triples of the current /terms/ schema.
  * `Compare`, `CompareChecks`: slot-by-slot comparison of page and schemas.
  * `Rdfs`, `RdfsModel`: RDFS-with-OWL-constraints semantics, a sound closure, and a model of
    closed graphs (for non-entailment).
  * `Dcam`: Abstract Model (resource, description set, vocabulary models) and the literal /
    non-literal range rules.
  * `DcChecks`: checks of document statements and entailments.
  * `FoafRdf1/2`, `FoafHtml`, `Foaf`: FOAF data, comparison and checks.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms
open V

/-- The main results in one statement. -/
theorem main_results :
    -- the only formal difference between page and 2020 schemas: the sub-property rows
    iriDisagreements schema2020 htmlTerms = subPropTerms.map (·.iri, Slot.subPropertyOf) ∧
    iriDisagreements schemaCurrent htmlTerms = [] ∧
    -- dangling `dcterms:Extent`, datatype `dcterms:Period` as a range-includes value
    (htmlTerms.flatMap fun r => (r.refs.filter fun i =>
        !(htmlTerms.map (·.iri)).contains i && !externalRefs.contains i).map (r.iri, ·)) =
      [(dcterms_format, dcterms_Extent)] ∧
    -- sub-property entailment holds with the current schemas, fails with the 2020 ones
    Entails (schemaCurrent ++ exData) ⟨u_example_org_doc1, dc_creator, .iri u_example_org_artist⟩ ∧
    ¬ Entails (schema2020 ++ exData) ⟨u_example_org_doc1, dc_creator, .iri u_example_org_artist⟩ ∧
    -- literal range: no formal effect in RDFS, inconsistency in the Abstract Model
    (∃ (D : Type) (I : Interp D), Model I (schema2020 ++ titleIriData)) ∧
    ¬ ConsistentWith dcVocab titleIriDescriptionSet :=
  ⟨iri_slots_2020, iri_slots_current, dangling_refs, current_entails_dc_creator,
   schema2020_not_entails_dc_creator, title_iri_rdfs_consistent, title_iri_dcam_inconsistent⟩

end Owl2Verify.SemWeb.Full.DcTerms
