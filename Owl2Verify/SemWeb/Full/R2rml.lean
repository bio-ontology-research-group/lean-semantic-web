import Owl2Verify.SemWeb.Full.R2rml.Core
import Owl2Verify.SemWeb.Full.R2rml.Mapping
import Owl2Verify.SemWeb.Full.R2rml.Output
import Owl2Verify.SemWeb.Full.R2rml.Graph
import Owl2Verify.SemWeb.Full.R2rml.Examples
import Owl2Verify.SemWeb.Full.R2rml.Resolve
import Owl2Verify.SemWeb.Full.R2rml.Completion

/-!
  Owl2Verify.SemWeb.Full.R2rml

  Complete Lean translation of "R2RML: RDB to RDF Mapping Language", W3C Recommendation
  27 September 2012 (https://www.w3.org/TR/r2rml/), namespace
  `Owl2Verify.SemWeb.Full.R2rml`.  Parts:
  * `Core`     — RDF terms and datasets, the R2RML vocabulary (§4.1, App. B), SQL identifiers
                 and queries (§5), natural and datatype-override mappings (§10), IRI-safe
                 version (§7.3); parameters for SQL, datatype conversion and IRI syntax;
  * `Mapping`  — abstract mapping (§5–§9), templates, term types, language tags, datatypes,
                 inverse expressions (§7), the generated RDF term (§11.2);
  * `Output`   — joint SQL queries (§8), the §11.1 algorithm, output dataset, data errors
                 and data validators (§4, §4.3), MUST/SHOULD checks on mappings;
  * `Graph`    — R2RML mapping graphs: shortcut expansion (§7.1), reading, Appendix B.1
                 class conditions and disjointness, §4.1 SHOULD clauses;
  * `Examples` — the worked examples of the specification checked by `decide`;
  * `Resolve`  — RFC 3986 §5.2 relative resolution, for the §4 concatenation claim;
  * `Completion` — completion pass (Dec 2026): default mappings (§4.4), SQL query text
                 (§5.2), §10.4 string contexts, §10.2 extension rows and lexical forms,
                 §11 blank-node renaming, and a sample of the W3C R2RML test cases.
  Coverage: audit/semweb/coverage/r2rml.md.
-/
