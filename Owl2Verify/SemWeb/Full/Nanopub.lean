import Owl2Verify.SemWeb.Full.Nanopub.Rdf
import Owl2Verify.SemWeb.Full.Nanopub.Guidelines
import Owl2Verify.SemWeb.Full.Nanopub.Trusty
import Owl2Verify.SemWeb.Full.Nanopub.Examples
import Owl2Verify.SemWeb.Full.Nanopub.TrustyExamples
/-!
  Owl2Verify.SemWeb.Full.Nanopub

  Nanopublication Guidelines (community working draft, https://nanopub.net/guidelines/working_draft/,
  page last modified 10 December 2026; no date in the document itself), translated in full, and
  the Trusty URI Specification, Version 1 (23 February 2015), as far as nanopublications use it:

  * `Nanopub.Rdf` — RDF 1.1 terms, triples, quads; string comparison by code point; UTF-8.
  * `Nanopub.Guidelines` — §1-§3 parts and head graph, MUST/SHOULD statements; §4 the ontology
    as data with a semantics for its axiom forms; §5 the ten well-formedness criteria and a
    decision procedure proved equivalent; §6 the query template and the proof that it extracts
    a well-formed nanopublication completely.
  * `Nanopub.Trusty` — Definitions 1-4, modules FA, RA, RB (preprocessing, the nine ordering
    rules, serialisation), file extensions, and Guidelines §7 (integrity key). SHA-256 and
    language-tag canonicalisation are parameters.
  * `Nanopub.Examples` — the guidelines' examples and negative cases.
  * `Nanopub.TrustyExamples` — the specification's examples and a sample of the official test
    suite.

  Coverage, limits and observations: audit/semweb/coverage/nanopub.md.
-/

namespace Owl2Verify.SemWeb.Full.Nanopub
end Owl2Verify.SemWeb.Full.Nanopub
