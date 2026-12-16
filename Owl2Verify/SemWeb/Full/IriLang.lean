import Owl2Verify.SemWeb.Full.IriLang.Abnf
import Owl2Verify.SemWeb.Full.IriLang.Uri
import Owl2Verify.SemWeb.Full.IriLang.Resolve
import Owl2Verify.SemWeb.Full.IriLang.Normalize
import Owl2Verify.SemWeb.Full.IriLang.Iri
import Owl2Verify.SemWeb.Full.IriLang.LangTag
import Owl2Verify.SemWeb.Full.IriLang.Matching
import Owl2Verify.SemWeb.Full.IriLang.Registry
import Owl2Verify.SemWeb.Full.IriLang.RegistryChecks
import Owl2Verify.SemWeb.Full.IriLang.Advice

/-!
  Owl2Verify.SemWeb.Full.IriLang

  Lean translation (drafted 11 Dec 2026) of the IETF documents the Semantic Web specifications
  rest on:

  * RFC 3986 "Uniform Resource Identifier (URI): Generic Syntax" (January 2005) with its
    verified errata: Appendix A ABNF (`Uri`), §3 component parse and §5.3 recomposition (`Uri`),
    §5 reference resolution with every example of §5.4 (`Resolve`), §6 normalization and the
    comparison ladder (`Normalize`);
  * RFC 3987 "Internationalized Resource Identifiers (IRIs)" (January 2005) with its errata:
    IRI ABNF, ucschar/iprivate, §3.1 IRI-to-URI mapping with UTF-8 percent-encoding, §3.2
    URI-to-IRI conversion, §4 bidi rules, §5 comparison (`Iri`);
  * BCP 47: RFC 5646 "Tags for Identifying Languages" (September 2009): §2.1 ABNF with the
    grandfathered tags, well-formedness, §2.1.1 case, §4.4 truncation (`LangTag`); the registry
    format, validity, stability, canonicalization and extlang form with the registry as a
    parameter (`Registry`, checked in `RegistryChecks`); RFC 4647 "Matching of Language Tags"
    (September 2006): ranges, basic and extended filtering, lookup (`Matching`).

  Delegated algorithms are parameters: Unicode Normalization Form C, IDNA ToASCII, the Unicode
  bidirectional character classes, the IANA registries' contents, per-scheme normalization
  rules, and language-range canonicalization.
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-- The main results, gathered for the axiom check. -/
theorem main_results :
    (∀ s, recompose (parse s) = s) ∧
    (∀ s, mapStep2 true (mapStep2 true s) = mapStep2 true s) ∧
    (∀ old new : Registry, Stable old new → ∀ s, valid old s = true → valid new s = true) :=
  ⟨recompose_parse, fun s => mapStep2_idempotent true s, fun o n h s hv => valid_stable o n h s hv⟩

end Owl2Verify.SemWeb.Full.IriLang
