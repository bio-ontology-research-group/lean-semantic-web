import Owl2Verify.SemWeb.Full.Grddl.Basic
import Owl2Verify.SemWeb.Full.Grddl.Discovery
import Owl2Verify.SemWeb.Full.Grddl.Rules
import Owl2Verify.SemWeb.Full.Grddl.Agent
import Owl2Verify.SemWeb.Full.Grddl.Complete
import Owl2Verify.SemWeb.Full.Grddl.TestKit
import Owl2Verify.SemWeb.Full.Grddl.Props
import Owl2Verify.SemWeb.Full.Grddl.SpecExamples
import Owl2Verify.SemWeb.Full.Grddl.Tests
/-!
  Owl2Verify.SemWeb.Full.Grddl

  Gleaning Resource Descriptions from Dialects of Languages (GRDDL), W3C Recommendation
  11 September 2007, translated in full, with the GRDDL Test Cases (W3C Recommendation, same
  date) as the source of checks:

  * `Grddl.Basic` — RDF terms, graphs, merge and isomorphism; space-separated tokens
    (`#stok`); a model of the XPath data model; IRI resolution as a parameter; base IRIs
    ([XMLBASE], XHTML `base`, the RFC 3986 5.1 layering of the "Base IRI considerations"
    appendix).
  * `Grddl.Discovery` — `#rule_GRDDL_transformation`, `#rule_metadata_profile_name`,
    `#rule_tlrel` as executable functions; RDF/XML recognition (Section 3).
  * `Grddl.Rules` — the parameters (`Web`: HTTP/content negotiation, RDF/XML parser, XSLT
    processor, other mechanisms, resolution); `#rule_txprop`; GRDDL transformations and
    GRDDL results as one mutual inductive definition (`#rule_result`, `#rule_merge`,
    `#rule_nstx`, `#rule_rdfxbase`, `#rule_profiletrans`); monotonicity; the vocabulary of
    Section 9.
  * `Grddl.Agent` — the GRDDL-aware agent of Section 7 (fuel-bounded recursion, loop
    detection, policy), proved sound (`agentResults_sound`, `agentMerged_sound`); the cache
    advice of Section 3; Section 8 as a sandbox, proved to only remove results.
  * `Grddl.Complete` — completeness of the agent up to merge (`isResult_iff_reach`), and the
    Section 8 guard (`Web.Guarded`, `sandboxed_only_enabled`).
  * `Grddl.TestKit` — stand-ins for the parameters used by the checks (not translations).
  * `Grddl.Props` — structural facts and base-IRI appendix checks.
  * `Grddl.SpecExamples`, `Grddl.Tests` — the document's examples and a sample of the test
    cases.

  Coverage, limits and observations: audit/semweb/coverage/grddl.md.
-/

namespace Owl2Verify.SemWeb.Full.Grddl
end Owl2Verify.SemWeb.Full.Grddl
