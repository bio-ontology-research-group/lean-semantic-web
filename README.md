# Lean Semantic Web

Lean 4 translations of 104 Semantic Web specifications (RDF, OWL 2, SPARQL, SHACL, ShEx, JSON-LD, RIF, SKOS, PROV, Verifiable Credentials, DID, Solid, ActivityPub, GeoSPARQL, OBO and others), used to find places where the texts are contradictory, ambiguous or wrong, and tests of the defects on open-source implementations. Of 14,615 normative items, 94% are translated as written (with delegated parts such as Unicode tables taken as input); about 13,000 theorems are machine-checked, all free of `sorry` and of axioms beyond Lean's standard three. The results, with the specification passages, test inputs and links into the Lean code, are published at <https://bio2vec.net/lean-semantic-web/>.

The translation and the testing were done with substantial help from AI coding agents; confirmed defects were reviewed against the specification text.

## Quick Start

### Build and verify axioms

Requires [`elan`](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain in [`lean-toolchain`](lean-toolchain), `leanprover/lean4:v4.36.0`):

```bash
lake build
lake env lean AuditAxioms.lean
```

On thread-constrained hosts:

```bash
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake build -- -j 1
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake env lean -j 1 AuditAxioms.lean
```

### Use as a Lake dependency

Add to another Lean 4 project's `lakefile.toml`:

```toml
[[require]]
name = "Owl2Verify"
git = "https://github.com/bio-ontology-research-group/owl2verify"
rev = "main"
```

## License

BSD 3-Clause License — see [`LICENSE`](LICENSE).
