# Lean Semantic Web

Lean 4 translations of 104 Semantic Web specifications (RDF, OWL 2, SPARQL, SHACL, ShEx, JSON-LD, RIF, SKOS, PROV, Verifiable Credentials, DID, Solid, ActivityPub, GeoSPARQL, OBO and others), used to find places where the texts are contradictory, ambiguous or wrong, and tests of the defects on open-source implementations. Of 14,615 normative items, 94% are translated as written (with delegated parts such as Unicode tables taken as input); about 13,000 theorems are machine-checked, all free of `sorry` and of axioms beyond Lean's standard three. The results, with the specification passages, test inputs and links into the Lean code, are published at <https://bio2vec.net/lean-semantic-web/>.

The translation and the testing were done with substantial help from AI coding agents; confirmed defects were reviewed against the specification text.

## Results

| | Count |
|---|---:|
| Defects in normative text | 219 |
| Minor flaws (ambiguities, informative text, limited effect) | 1,339 |
| Of these, already reported elsewhere | 176 |

How the normative defects behave in open-source implementations:

| Effect | Defects |
|---|---:|
| Wrong or divergent answers on published data or in user reports | 10 |
| Implementations give different answers on a constructed input | 78 |
| All implementations depart from the text in the same way | 84 |
| Implementations follow the literal text | 27 |
| No effect found | 8 |
| Cannot be tested: no open-source implementation | 12 |

The minor flaws were tested in the same way:

| Effect | Minor flaws |
|---|---:|
| Wrong or divergent answers on published data or in user reports | 10 |
| Implementations give different answers on a constructed input | 196 |
| All implementations depart from the text in the same way | 353 |
| Implementations follow the literal text | 221 |
| No effect found | 220 |
| Cannot be tested: no open-source implementation, or purely editorial | 126 |
| Not applicable: nothing an implementation could do differently | 213 |

Issues filed with the maintainers of the specifications are listed in [`defects/ISSUES.md`](defects/ISSUES.md).

## Layout

| Where | What |
|---|---|
| [`LeanSemanticWeb/Specs/`](LeanSemanticWeb/Specs/) | One Lean module per specification group (105 modules, about 450,000 lines); every normative definition, rule, grammar production and algorithm, with the section number in its doc comment |
| [`LeanSemanticWeb/Logic/`](LeanSemanticWeb/Logic/) | Focused models of the logic layer (RDF semantics, OWL 2 structure, profiles and RDF-Based Semantics, SPARQL query and entailment, SHACL, RIF, vocabularies) and a SROIQ semantics core with a verified countermodel checker |
| [`coverage/`](coverage/README.md) | For each specification, every normative item and how it is translated: in full, with a delegated part as a parameter, simplified, or omitted |
| [`defects/`](defects/README.md) | The defects, one report per group of specifications: the passage, why it is wrong, the Lean theorem that shows it, prior reports, and the effect on implementations; [`defects/logic/`](defects/logic/README.md) covers the logic-layer models |
| [`tests/`](tests/) | Inputs, commands, tool versions and raw outputs of the implementation tests, one directory per group; [`tests/retest/`](tests/retest/) holds the later test rounds with one `results.json` per round |
| [`AuditAxioms.lean`](AuditAxioms.lean) | Checks every theorem of every module for forbidden axioms |

## Build and check

Requires [`elan`](https://github.com/leanprover/elan), which installs the pinned toolchain in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`). There are no other dependencies.

```bash
lake build
lake env lean AuditAxioms.lean
```

The audit fails if any theorem depends on `sorry` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The build is large; on hosts with little memory, use

```bash
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake build
```

To use the library from another Lean 4 project, add to its `lakefile.toml`:

```toml
[[require]]
name = "LeanSemanticWeb"
git = "https://github.com/bio-ontology-research-group/lean-semantic-web"
rev = "main"
```

## License

BSD 3-Clause License, see [`LICENSE`](LICENSE).
