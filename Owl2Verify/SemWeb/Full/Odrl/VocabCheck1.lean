import Owl2Verify.SemWeb.Full.Odrl.Vocab

/-!
# ODRL vocabulary: comparison results (document against ontology)

Theorems about the vocabulary document, the published ontology and the vocabulary data of
`Core.lean`; the definitions are in `Vocab.lean`.
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-! ## Document against ontology, results -/

/-- The only differences between the vocabulary document and the ontology are the spelling of
the Creative Commons term for commercial use: the document's identifier of 4.4.8 is
`cc:CommericalUse` (also in the "Instances" of 3.11.1 and "Included By" of 3.12.1), the
ontology's is `cc:CommercialUse` (which the document's own appendix A also uses). -/
theorem docVsOntology_only_cc_spelling :
    docVsOntology.map (fun d => (d.term, d.field)) =
      [("odrl:Action", "instances"), ("odrl:use", "includedBy"),
       ("cc:CommericalUse", "missing in ontology")] := by
  decide +kernel

/-- Document terms the ontology lacks. -/
theorem docNotInOnt_eq : docNotInOnt = ["cc:CommericalUse"] := by decide +kernel

/-- Ontology terms the document lacks: the ontology header, the core profile individual of IM 3.4
(`odrl:core`, not a term entry of VOC 3), and the correctly spelled `cc:CommercialUse`. -/
theorem ontNotInDoc_eq : ontNotInDoc = ["odrl:", "odrl:core", "cc:CommercialUse"] := by decide +kernel

/-- Appendix A and the ontology flag the same terms as deprecated. -/
theorem deprecated_agree : sameSet docDeprecatedNames ontDeprecatedNames = true := by decide +kernel

/-- "Deprecated By" of appendix A agrees with the ontology's `skos:exactMatch`/`owl:sameAs`. -/
theorem deprecatedBy_agree : deprecatedByDiffs = [] := by decide +kernel


end Owl2Verify.SemWeb.Full.Odrl
