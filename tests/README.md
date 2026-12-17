# Implementation tests

Each defect in [`../defects/`](../defects/README.md) that can be observed in software was run on
open-source implementations. One directory per group of specifications holds the inputs
(`cases/`), the exact commands and tool versions (`COMMANDS.md` or `README.md`), the runner
scripts, and the complete raw outputs (`outputs/`).

[`retest/`](retest/) holds the later test rounds, one directory per round. Each has the same
layout plus `results.json`: per defect, the effect (implementations disagree, all repair the text
the same way, follow the literal text, no effect, or cannot be tested), the input, and for each
implementation its version, behaviour and an excerpt of the saved output. Third-party tools and
their sources are not included; `COMMANDS.md` says where each was obtained.

[`logic/`](logic/) holds the inputs and tests for the logic-layer models in
[`../LeanSemanticWeb/Logic/`](../LeanSemanticWeb/Logic/).

Local paths in the outputs are shortened to `$DATA` and `$HOME`.
