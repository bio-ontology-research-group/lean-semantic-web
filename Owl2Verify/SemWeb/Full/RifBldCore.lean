import Owl2Verify.SemWeb.Full.RifBldCore.Syntax
import Owl2Verify.SemWeb.Full.RifBldCore.Semantics
import Owl2Verify.SemWeb.Full.RifBldCore.Ebnf
import Owl2Verify.SemWeb.Full.RifBldCore.Xml
import Owl2Verify.SemWeb.Full.RifBldCore.Core
import Owl2Verify.SemWeb.Full.RifBldCore.Examples
import Owl2Verify.SemWeb.Full.RifBldCore.SemExamples
import Owl2Verify.SemWeb.Full.RifBldCore.Fld
import Owl2Verify.SemWeb.Full.RifBldCore.XmlSchema
import Owl2Verify.SemWeb.Full.RifBldCore.XmlTreatment
import Owl2Verify.SemWeb.Full.RifBldCore.Transform

/-!
# RIF Basic Logic Dialect and RIF Core Dialect (Second Edition, W3C REC 5 February 2013)

Complete Lean translation (coverage: `audit/semweb/coverage/rif-bld-core.md`).

* `Syntax`      — RIF-BLD §2.1–2.5: alphabet, terms, formulas, annotations, documents, contexts,
                  imports, external schemas, well-formedness.
* `Ebnf`        — RIF-BLD §2.6 (informative EBNF), as predicates on the abstract syntax.
* `Semantics`   — RIF-BLD §3: truth values, semantic structures, term mapping, truth valuation,
                  renaming, multi-structures, documents, models, entailment; §5 conformance;
                  §6.2/6.4 (truth order, strictness).
* `Xml`         — RIF-BLD §4: the presentation-to-XML mapping χ[bld]; valid and admissible XML.
* `Core`        — RIF-Core §2 (restrictions, EBNF), §4 (semantics), §6.1 safeness, §6.2 strong
                  safeness, §7 conformance.
* `Examples`, `SemExamples` — the documents' examples and claims, checked.
* `Fld` — the formal content of BLD §6 (signatures of BLD as an FLD specialization).
* `XmlSchema` — BLD Appendix 9 and Core Appendix 10: the XML Schemas as validators.
* `XmlTreatment` — BLD §4.1 xml:lang, §4.2/4.3.2 entities and xml:base (with RFC 3986 §5.2
                  resolution, delegated by RIF-DTB §2.2.3), Example 8 in full; Core Appendix 11.
* `Transform` — the transformations named in BLD §5 (Or elimination, named to positional).
-/
