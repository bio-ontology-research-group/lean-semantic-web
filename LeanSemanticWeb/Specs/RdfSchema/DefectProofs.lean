import LeanSemanticWeb.Specs.RdfSchema

/-!
# RDF Schema 1.1: defect statements (batch d8, entry NRDFM-7)
-/

namespace LeanSemanticWeb.Specs.RdfSchema.DefectProofs

open LeanSemanticWeb.Specs.RdfSchema

/-- The properties of the list (5.2), container (5.1) and reification (5.3) vocabularies whose
domain and range the text states. -/
def listContainerReifProps : List N :=
  [S.first, S.rest, S.member, S.subject, S.predicate, S.object]

/-- The statements of `specStmts` that state a domain or range of one of those properties. -/
def domainRangeStmts : List Stmt :=
  specStmts.filter fun st => st.triples.any fun t =>
    (decide (t.p = S.domain) || decide (t.p = S.range)) && decide (t.s ∈ listContainerReifProps)

/-- NRDFM-7, Sections 5.1.6, 5.2.2, 5.2.3, 5.3.2-5.3.4: there are such statements, every one of them
is in a section that the document marks "This section is non-normative", and each of their
domain and range triples is nevertheless among the RDFS axiomatic triples of RDF 1.1 Semantics
(`mtRdfsAx`), the only place where they are binding. Uses the module's `specStmts` (with its
`normative` flag) and `mtRdfsAx`; the filter `domainRangeStmts` is a helper defined here. -/
theorem nrdfm_7_domain_range_in_nonnormative_sections :
    domainRangeStmts.length = 10 ∧
    domainRangeStmts.all (fun st => !st.normative) = true ∧
    domainRangeStmts.all (fun st => st.triples.all fun t =>
      !(decide (t.p = S.domain) || decide (t.p = S.range)) || decide (t ∈ mtRdfsAx)) = true := by
  decide +kernel

end LeanSemanticWeb.Specs.RdfSchema.DefectProofs
