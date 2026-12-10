# Owl2Verify (Anonymous Review Artifact)

Standalone, zero-dependency **Lean 4** library (`v4.36.0`) and extended conformance regression suite (`W3C-DL-Ext`) accompanying our anonymous ESWC 2027 Research Track submission on auditing and repairing the OWL 2 DL logic layer.

## Modules (`2,610` lines, `53` kernel-checked theorems)

| Module | Lines | Audited Theorems | Scope |
|---|---:|---:|---|
| [`Owl2Verify/Section11.lean`](Owl2Verify/Section11.lean) | 1,460 | 23 | Direct model-theoretic RBox semantics; proved equisatisfiability of inverse-closed and self-inverse equivalent-role collapsing (`collapse_models_iff`, `general_collapse_models_iff`, plus explicit self-inverse witness `self_inv_naive_collapse_loses_sym` on `{r <= s, s <= r^-}`, closing Horrocks, Kutz, and Sattler 2006 Fn. 2); separation theorems between literal W3C Section 11.2 (cf. Stefanoni, Oxford DPhil thesis 2015, Ch. 12, doi:10.5287/ora-wvjoga9qg) and Amended Section 11.2 (`R_gap`, `{r <= s, s <= r, r o r <= s}`); bridge theorem to HKS Def. 2 regularity (`amended_implies_hks_regular`); proved-sound and complete rank-certificate validator (`checkRankCertificate_sound_full`, `checkRankCertificate_complete`, `amended_iff_rankCertificate`, verified on live `O_EFO` and `O_4`); pure-deletion tolerant-repair soundness and exactness contract. |
| [`Owl2Verify/CalculusFixes.lean`](Owl2Verify/CalculusFixes.lean) | 507 | 12 | Unsatisfiability of the IJCAI 2018 nominal consequence-based root order (`tc_def3_unsat`, `tc_def3_unsat_binary`), constructive repair (`tc_def3_repaired_exists`), and direct verification of the AIJ 2021 Definition 7 resolution (`aij2021_def7_satisfiable`); IJCAI 2018 `r-Succ` guard deadlock and complete repair on `O_nom`; independent Lean 4 proof of `EL++` completion quotient `~` non-transitivity and `A`-extension repair; self-loop-aware `SHIQ`/`SROIQ` B3c blocking repair. |
| [`Owl2Verify/Certify.lean`](Owl2Verify/Certify.lean) | 643 | 18 | Reasoner-agnostic OWL 2 DL direct-semantics core and proved-sound finite countermodel checker (`checkFinModel_sound`, `checkNonEntail_sound`); kernel-checked entailment certificates for `O_EFO`, `O_4`, `O_1`--`O_3`, `O_5`, `O_7`, and `O_8`; all six minimality countermodels of `J_EFO`; consistency countermodels for `O_blk` and `O_abx`. |

Every theorem listed in [`AuditAxioms.lean`](AuditAxioms.lean) is checked deterministically by the Lean 4 kernel using only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorryAx`** and **zero `Lean.ofReduceBool`**.

## Quick Start

Requires [`elan`](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.36.0` from [`lean-toolchain`](lean-toolchain)):

```bash
lake build
lake env lean AuditAxioms.lean
```

On thread-constrained hosts:

```bash
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake build -- -j 1
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake env lean -j 1 AuditAxioms.lean
```

## Extended Conformance Suite (`w3c_ext/`)

[`w3c_ext/`](w3c_ext/) contains **`W3C-DL-Ext` (v0.1)**, 16 minimal OWL 2 Functional-Style Syntax tests covering:

- **Validator policy (`Ext-Spec-01`..`02`):** non-regular `R_gap` and equivalent-role transitivity `{r <= s, s <= r, r o r <= s}`.
- **Semantic reasoning regressions (`Ext-Spec-03`..`04`, `Ext-Calc-05`..`08`, `Ext-Int-09`..`13`, `Ext-DT-14`..`16`):** live EFO 7-axiom non-monotonicity reproducer `Ext-Spec-03-EFO-NonMono.ofn` (`O_EFO`), equivalent-role chain transitivity `O_4`, nominal `r-Succ` witness `O_nom`, blocking witnesses `O_blk` and `O_abx`, `SRIQ` ordering witness `O_ord1`, interaction witnesses `O_1`--`O_3`, `O_7`, `O_8`, and datatype corner cases (`T24:00:00Z`, `O_6`, ORE 15682).

Logged evaluation outputs across twelve reasoners live in [`w3c_ext/results/`](w3c_ext/results/), alongside portable harnesses ([`RunW3CExtOwlApi.java`](w3c_ext/RunW3CExtOwlApi.java), [`run_w3c_ext_native.py`](w3c_ext/run_w3c_ext_native.py)) and the suite generator ([`generate_w3c_ext.py`](w3c_ext/generate_w3c_ext.py)).

## License

BSD 3-Clause License -- see [`LICENSE`](LICENSE).
