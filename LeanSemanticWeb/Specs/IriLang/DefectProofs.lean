import LeanSemanticWeb.Specs.IriLang.LangTag

/-!
  LeanSemanticWeb.Specs.IriLang.DefectProofs

  Statements of audited defects of the IRI / language-tag specifications over the existing
  transcription (`LangTag`).
-/

namespace LeanSemanticWeb.Specs.IriLang.DefectProofs

open LeanSemanticWeb.Specs.IriLang

/-- IRI-LANG-O8, RFC 5646 §4.4.2: the transcribed truncation step ("progressively removing
subtags ...; if the resulting tag ends with a single-character subtag, that subtag and its
preceding "-" MUST also be removed") turns the well-formed tags "x-abc" (private use) and
"i-klingon" (grandfathered) into the empty string, which is not a well-formed language tag, so
the rule's own requirement "MUST NOT permit ... the formation of invalid tags" cannot be met for
them; also `truncate` to a 4-character buffer gives the empty string. -/
theorem iri_lang_o8_truncation_empty :
    wellFormed (S "x-abc") = true ∧ wellFormed (S "i-klingon") = true ∧
    truncStep (S "x-abc") = [] ∧ truncStep (S "i-klingon") = [] ∧
    truncate 4 (S "x-abc") = [] ∧
    wellFormed (truncStep (S "x-abc")) = false ∧ wellFormed (truncStep (S "i-klingon")) = false := by
  decide +kernel

end LeanSemanticWeb.Specs.IriLang.DefectProofs
