import LeanSemanticWeb.Specs.RoCrate.Examples2

/-!
  LeanSemanticWeb.Specs.RoCrate.DefectProofs

  Statements of audited defects of the RO-Crate 1.2 text over the existing transcription.
-/

namespace LeanSemanticWeb.Specs.RoCrate.DefectProofs

open LeanSemanticWeb.Specs.RoCrate

/-- RO-CRATE-X1, Data Entities, File: the text says a File "MAY have also a `contentURL`
property", but the RO-Crate context defines `contentUrl`. In the transcribed context map the
spelling `contentURL` is not a term, and a File entity written with it fails the transcribed
rule "terms MUST be defined" (`termsDefined`), while the same entity with `contentUrl` passes. -/
theorem ro_crate_x1_contentURL :
    refCtx (cs! "contentURL") = none ∧
    refCtx (cs! "contentUrl") = some (cs! "http://schema.org/contentUrl") ∧
    ((crateOf (cs! "./") (cs! "{\"@id\": \"a.csv\", \"@type\": \"File\", \"contentURL\": \"http://example.com/a.csv\"}")).map
      fun d => termsDefined {} d) = some false ∧
    ((crateOf (cs! "./") (cs! "{\"@id\": \"a.csv\", \"@type\": \"File\", \"contentUrl\": \"http://example.com/a.csv\"}")).map
      fun d => termsDefined {} d) = some true := by
  decide +kernel

end LeanSemanticWeb.Specs.RoCrate.DefectProofs
