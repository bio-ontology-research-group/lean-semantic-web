# Lean Semantic Web

Lean 4 translations of 104 Semantic Web specifications (RDF, OWL 2, SPARQL, SHACL, ShEx, JSON-LD, RIF, SKOS, PROV, Verifiable Credentials, DID, Solid, ActivityPub, GeoSPARQL, OBO and others), used to find places where the texts are contradictory, ambiguous or wrong, and tests of the defects on open-source implementations. Of 14,615 normative items, 94% are translated as written (with delegated parts such as Unicode tables taken as input); about 13,000 theorems are machine-checked, all free of `sorry` and of axioms beyond Lean's standard three. The results, with the specification passages, test inputs and links into the Lean code, are published at <https://bio2vec.net/lean-semantic-web/>.

The translation and the testing were done with substantial help from AI coding agents; confirmed defects were reviewed against the specification text.

## Contents

| Where | What |
|---|---|
| [`Owl2Verify/SemWeb/Full/`](Owl2Verify/SemWeb/Full/) | One Lean module per specification group (105 modules, about 450,000 lines) |
| [`audit/semweb/coverage/`](audit/semweb/coverage/README.md) | For each specification, every normative item and how it is translated: in full, as a parameter for a delegated part, simplified, or omitted |
| [`audit/semweb/newdefects/`](audit/semweb/newdefects/README.md) | The defects: the passage, why it is wrong, the Lean theorem that shows it, and the test results |
| [`semweb_ext/`](semweb_ext/) | Test inputs and recorded outputs of the open-source implementations |
| [`Owl2Verify/SemWeb/`](Owl2Verify/SemWeb/), [`Owl2Verify/*.lean`](Owl2Verify/) | Deeper treatments of the logic layer: OWL 2 DL regularity, profiles, RDF-Based Semantics, SPARQL entailment, RIF, SHACL |
| [`w3c_ext/`](w3c_ext/) | An extended OWL 2 DL conformance suite with results for twelve reasoners |

## Build and check

Requires [`elan`](https://github.com/leanprover/elan), which installs the pinned toolchain in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`). There are no other dependencies.

```bash
lake build
lake env lean AuditAxiomsSemWebFull.lean   # every theorem of the specification translations
lake env lean AuditAxiomsSemWeb.lean       # the logic-layer modules
lake env lean AuditAxioms.lean             # the OWL 2 DL modules
```

Each audit fails if any theorem depends on `sorry` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The full build is large; on hosts with little memory, use

```bash
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake build -- -j 1
```

To use the library from another Lean 4 project, add to its `lakefile.toml`:

```toml
[[require]]
name = "Owl2Verify"
git = "https://github.com/bio-ontology-research-group/lean-semantic-web"
rev = "main"
```

## License

BSD 3-Clause License, see [`LICENSE`](LICENSE).
