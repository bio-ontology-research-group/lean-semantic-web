import Owl2Verify.SemWeb.Full.Rml.Rdf
import Owl2Verify.SemWeb.Full.Rml.Syntax
import Owl2Verify.SemWeb.Full.Rml.Eval
import Owl2Verify.SemWeb.Full.Rml.Output
import Owl2Verify.SemWeb.Full.Rml.Toy
import Owl2Verify.SemWeb.Full.Rml.CoreExamples
import Owl2Verify.SemWeb.Full.Rml.Graph
import Owl2Verify.SemWeb.Full.Rml.GraphExamples
import Owl2Verify.SemWeb.Full.Rml.Io
import Owl2Verify.SemWeb.Full.Rml.Cc
import Owl2Verify.SemWeb.Full.Rml.Fnml
import Owl2Verify.SemWeb.Full.Rml.Star
import Owl2Verify.SemWeb.Full.Rml.Original

/-!
  Owl2Verify.SemWeb.Full.Rml

  Lean translation of the RDF Mapping Language (RML) of the W3C Knowledge Graph Construction
  Community Group (Draft Community Group Reports, not W3C Recommendations), namespace
  `Owl2Verify.SemWeb.Full.Rml`:
  * RML-Core (16 March 2026) — main document, translated completely;
  * RML-IO (16 March 2026), RML-CC (25 February 2025), RML-FNML (07 December 2026),
    RML-star (10 May 2023) — secondary modules;
  * the original rml.io RML (v1.1.2, 20 June 2024) — vocabulary comparison only.
  Parts:
  * `Rdf`      — RDF terms (with RDF-star quoted triples), datasets, vocabulary of all modules,
                 n-ary Cartesian product (§13), string templates (§7.1.3), IRI-safe and URI-safe (§8.3.1);
  * `Syntax`   — abstract syntax of mappings (Core + IO + CC + FNML + star extension points) and
                 the execution environment with its PARAMETERS;
  * `Eval`     — the mapping process: expressions, term generation rules (§12.2), joins (§9),
                 the §12.1 algorithm per logical iteration, FNML functions and conditions, CC
                 gather maps, star maps;
  * `Output`   — §12.1.1, the output dataset (§12), data validator (§4.2), CC merging and
                 rendering and the RMLCCV, IO target routing, MUST conditions on mappings;
  * `Toy`      — a concrete instance of the parameters for the examples;
  * `CoreExamples`, `GraphExamples` — RML-Core Examples 1–19 and §8.3.1, §11.2, §13;
  * `Graph`    — mapping graphs: reading, shortcuts (§8.1.1, §9.2.1), effective equality (§9.2),
                 §3.2 SHOULD conditions;
  * `Io`, `Cc`, `Fnml`, `Star` — the four modules' remaining definitions and their examples;
  * `Original` — the original RML vocabulary and its migration.
  Coverage: audit/semweb/coverage/rml.md.
-/
