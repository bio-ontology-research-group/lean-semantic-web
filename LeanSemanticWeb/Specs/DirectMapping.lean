import LeanSemanticWeb.Specs.DirectMapping.Core
import LeanSemanticWeb.Specs.DirectMapping.Completion

/-!
  LeanSemanticWeb.Specs.DirectMapping

  Complete Lean translation of **A Direct Mapping of Relational Data to RDF**, W3C
  Recommendation 27 September 2012 (https://www.w3.org/TR/rdb-direct-mapping/), namespace
  `LeanSemanticWeb.Specs.DirectMapping`, in two parts:
  * `DirectMapping/Core.lean`: Sections 2 and 3, Appendix A (A.2-A.4) and Appendix B, the
    examples of the document and the restatements of the earlier audit (the whole first
    translation, December 2026, unchanged apart from the separate `canonical` parameter);
  * `DirectMapping/Completion.lean`: the completion pass (R2RML 7.3 percent-encoding and
    RFC 3986 resolution transcribed, the two readings of the base IRI, views, the
    Section 2.1 note on reference objects, review NRDB-DM15, and a sample of the W3C
    RDB2RDF test suite).

  Coverage table: coverage/direct-mapping.md.
-/
