# Lean Semantic Web

Author: Robert Hoehndorf, Bio-Ontology Research Group, King Abdullah University of Science and Technology (KAUST).

Lean 4 translations of 104 Semantic Web specifications (RDF, OWL 2, SPARQL, SHACL, ShEx, JSON-LD, RIF, SKOS, PROV, Verifiable Credentials, DID, Solid, ActivityPub, GeoSPARQL, OBO and others), used to find places where the texts are contradictory, ambiguous or wrong, and tests of the defects on open-source implementations. Of 14,615 normative items, 94% are translated as written (with delegated parts such as Unicode tables taken as input); about 13,000 theorems are machine-checked, all free of `sorry` and of axioms beyond Lean's standard three. The results, with the specification passages, test inputs and links into the Lean code, are published at <https://bio2vec.net/lean-semantic-web/>.

The translation and the testing were done with substantial help from AI coding agents; confirmed defects were reviewed against the specification text.

The repository grew out of `Owl2Verify`, a library for the OWL 2 DL logic layer, which is described in the next sections.

## The OWL 2 DL layer (Owl2Verify)

Standalone, zero-dependency **Lean 4** library (`v4.36.0`) and extended conformance regression suite (`W3C-DL-Ext`) for verifying the **OWL 2 DL** logic layer: specification regularity rules, published calculus repairs, and independent reasoner certification.

Developed in the Bio-Ontology Research Group (KAUST), `Owl2Verify` accompanies our audit of the Semantic Web logic layer and complements the core calculus formalisations in [**Kobayashi-MaRust (KM)**](https://github.com/bio-ontology-research-group/kobayashi-marust) ([arXiv:2612.07506](https://arxiv.org/abs/2612.07506)).

### Modules (`2,610` lines, `53` kernel-checked theorems)

| Module | Lines | Audited Theorems | Scope |
|---|---:|---:|---|
| [`Owl2Verify/Section11.lean`](Owl2Verify/Section11.lean) | 1,460 | 23 | Direct model-theoretic RBox semantics; proved equisatisfiability of inverse-closed and self-inverse equivalent-role collapsing (`collapse_models_iff`, `general_collapse_models_iff`, plus explicit self-inverse witness `self_inv_naive_collapse_loses_sym` on `{r <= s, s <= r^-}`, closing Horrocks, Kutz, and Sattler 2006 Fn. 2); separation theorems between literal W3C Section 11.2 (whose alternating-cycle non-regularity flaw was first observed in Stefanoni, Oxford DPhil thesis 2015, Ch. 12, [doi:10.5287/ora-wvjoga9qg](https://doi.org/10.5287/ora-wvjoga9qg)) and Amended Section 11.2 (`R_gap`, `{r <= s, s <= r, r o r <= s}`); bridge theorem to HKS Def. 2 regularity (`amended_implies_hks_regular`); proved-sound **and complete** rank-certificate validator (`checkRankCertificate_sound_full`, `checkRankCertificate_complete`, `amended_iff_rankCertificate`, verified on live `O_EFO` and `O_4`); pure-deletion tolerant-repair soundness and exactness contract. |
| [`Owl2Verify/CalculusFixes.lean`](Owl2Verify/CalculusFixes.lean) | 507 | 12 | Unsatisfiability of the IJCAI 2018 nominal consequence-based root order (`tc_def3_unsat`, `tc_def3_unsat_binary`), constructive repair (`tc_def3_repaired_exists`), and direct verification of the AIJ 2021 Definition 7 resolution (`aij2021_def7_satisfiable`); IJCAI 2018 `r-Succ` guard deadlock and complete repair on `O_nom`; independent Lean 4 proof of `EL++` completion quotient `~` non-transitivity and `A`-extension repair; self-loop-aware `SHIQ`/`SROIQ` B3c blocking repair. |
| [`Owl2Verify/Certify.lean`](Owl2Verify/Certify.lean) | 643 | 18 | Reasoner-agnostic OWL 2 DL direct-semantics core and proved-sound finite countermodel checker (`checkFinModel_sound`, `checkNonEntail_sound`); kernel-checked entailment certificates for `O_EFO`, `O_4`, `O_1`--`O_3`, `O_5`, `O_7`, and `O_8`; all six minimality countermodels of `J_EFO`; consistency countermodels for `O_blk` and `O_abx`. |

Every theorem listed in [`AuditAxioms.lean`](AuditAxioms.lean) is checked deterministically by the Lean 4 kernel using only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorryAx`** and **zero `Lean.ofReduceBool`**.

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

## Extended Conformance Suite (`w3c_ext/`)

[`w3c_ext/`](w3c_ext/) contains **`W3C-DL-Ext` (v0.1)**, 16 minimal OWL 2 Functional-Style Syntax tests covering:

- **Specification gaps (`Ext-Spec-01`..`04`):** non-regular `R_gap`, equivalent-role transitivity `{r <= s, s <= r, r o r <= s}`, live EFO 7-axiom non-monotonicity reproducer `O_EFO`, and equivalent-role transitivity automaton loss `O_4`.
- **Calculus and blocking defects (`Ext-Calc-05`..`08`):** nominal consequence-based `r-Succ` witness `O_nom`, unprioritised blocking witnesses `O_blk` and `O_abx`, and `SRIQ` non-trigger ordering witness `O_ord1`.
- **Construct interactions (`Ext-Int-09`..`13`):** `O_1`--`O_3`, `O_7`, and `O_8`.
- **Datatype corner cases (`Ext-DT-14`..`16`):** `xsd:dateTime` `T24:00:00Z` equivalence, `rdf:langString` vs `xsd:string` range (`O_6`), and bounded `xsd:double` `DatatypeDefinition` equivalence (ORE 15682).

Logged evaluation outputs across twelve reasoners live in [`w3c_ext/results/`](w3c_ext/results/), alongside portable harnesses ([`RunW3CExtOwlApi.java`](w3c_ext/RunW3CExtOwlApi.java), [`run_w3c_ext_native.py`](w3c_ext/run_w3c_ext_native.py)) and the suite generator ([`generate_w3c_ext.py`](w3c_ext/generate_w3c_ext.py)).

## Semantic Web extension

[`Owl2Verify/SemWeb/`](Owl2Verify/SemWeb/) extends the audit beyond OWL 2 DL to ten further areas: RDF 1.1 Semantics, the RDF data model with Direct Mapping and RDFC-1.0, OWL 2 Mapping to RDF and RDF-Based Semantics, OWL 2 Profiles, the remaining OWL 2 structural restrictions and datatypes, SPARQL 1.1 Query, SPARQL 1.1 Entailment Regimes and Update, SHACL, RIF, and W3C vocabularies (SKOS, PROV, OWL-Time). The findings, their independent reviews, and what was refuted are summarised in [`audit/semweb/README.md`](audit/semweb/README.md); test inputs are in [`semweb_ext/cases/`](semweb_ext/cases/). Every theorem of these modules is checked for forbidden axioms by `lake env lean AuditAxiomsSemWeb.lean`.

### Full specification translations

`Owl2Verify/SemWeb/Full/` holds Lean translations of 105 specification groups (RDF 1.1 and 1.2
with their concrete syntaxes, RDF Schema, RDF/XML, RDFC-1.0, XSD datatypes, Direct Mapping, R2RML,
RML, RDFa, GRDDL, CSV on the Web, JSON-LD 1.1 with framing, the OWL 2 documents, SPARQL 1.1 and
1.2, SHACL 1.0, 1.2 and Advanced Features, ShEx, the RIF dialects, SWRL, N3, SKOS, PROV, OWL-Time,
SOSA/SSN, ORG, DCAT, Data Cube, LDP, Web Annotation, ODRL, Verifiable Credentials, Data Integrity,
DID Core, Solid, ActivityPub, GeoSPARQL, OBO format, SSSOM and others): about 450,000 lines.
Of 14,615 normative items, 12,665 are translated in full and 1,054 take a delegated part
(another standard or an implementation-defined choice) as a parameter; 755 are simplified and
141 omitted, as recorded item by item in
[`audit/semweb/coverage/`](audit/semweb/coverage/README.md). Every theorem is axiom-audited by
`lake env lean AuditAxiomsSemWebFull.lean`.

The first 32 translations produced 524 observations about the texts (the December 2026 extension produced 513 more; their audit confirmed 39 further defects in normative text and refuted 106, see the second-round section of the same report). An independent audit of each
([`audit/semweb/newdefects/`](audit/semweb/newdefects/README.md)) confirmed 41 defects in
normative text, found 55 already known and refuted 83; for 11 there is evidence of wrong or
divergent behaviour with real data, real code or user reports, and for about 20 more the tested
implementations disagree on constructed inputs.

## Relationship to Kobayashi-MaRust (KM)

`Owl2Verify` is self-contained (zero external Lean packages) and complements the larger Lean 4 formalisations of core description logic calculi and witness archives in [**bio-ontology-research-group/kobayashi-marust**](https://github.com/bio-ontology-research-group/kobayashi-marust):

- **KM** formalises type elimination for HKS-regular `SROIQ(D)`, `EL++` completion, nominal-free `SRIQ` consequence-based reasoning, optimised-blocking `SHIQ` TBoxes, and a new-nominal `SHOIQ` tableau, and archives the ORE 2015, generated, OBO Foundry, and BioPortal benchmark witnesses (described in Hoehndorf, *Building an OWL 2 DL reasoner with coding agents: development method and system description*, [arXiv:2612.07506](https://arxiv.org/abs/2612.07506)).
- **`Owl2Verify`** formalises the W3C OWL 2 specification layer itself (literal vs. amended Section 11.2, inverse-closed collapsing, tolerant-repair contracts), proves independent counterexamples and repairs for published calculus subtleties (IJCAI 2018 / AIJ 2021 nominal CB, `EL++` completion quotient `~`, `SHIQ`/`SROIQ` B3c), and provides a lightweight standalone countermodel and entailment certification kernel plus `W3C-DL-Ext`.

## License

BSD 3-Clause License — see [`LICENSE`](LICENSE).
