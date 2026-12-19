# LabOP audit: summary

**Target.** Laboratory Open Protocol language (LabOP, formerly PAML), "Version 1.0.0-alpha":
the LaTeX specification in Bioprotocols/labop-specification (commit 8bde3ce, 16 January 2023).
Reference implementation: the Python package `labop` 1.0a2 (Bioprotocols/labop, commit 2e2bd88,
2 January 2024), the only implementation. Suggested by Robert Goldman (SIFT).

**Translation.** All six sections, 243 normative items (225 as written, 8 simplified, 5 with an
explicit parameter, 5 omitted), in 2,219 lines of Lean; 39 theorems and 25 examples, no `sorry`,
no axioms beyond Lean's standard three. The 63 class descriptions and 79 property statements of
sections 4 and 5 are generated from the LaTeX source.

**Defects.** 36 in total.

| Severity | Count | Of these with a Lean statement | Tested on the implementation |
|---|---:|---:|---:|
| Major | 8 | 8 | 8 |
| Minor | 28 | 16 | 9 |

Of the major defects, the specification's own TODO notes acknowledge three in full or in part
(LABOP-1, 2, 6) and a note acknowledges a fourth (LABOP-4). One open issue in the specification
repository (number 12) covers a minor one. Nothing was filed.

**The three most important.**

1. **A control-flow record must have a value and must not have one (LABOP-1, section 5.6).**
   The prose says "If the edge is a uml:ControlFlow, then the value MUST NOT be set"; the
   property list says `edgeValue` is REQUIRED (and `edge` only OPTIONAL). Lean proves that no
   record of a token on a control flow satisfies both. In a test run of the implementation all
   11 control-flow records carry a value, a placeholder string `uml.ControlFlow`.
2. **An execution in progress cannot be recorded (LABOP-2, sections 5.3 and 3.7.1).** The text
   says a record may show an in-progress execution and only ever grows; it also requires an end
   time as soon as there is a start time, and exactly one `completedNormally` value. Lean proves
   that a valid in-progress record has no start time and that the outcome must be fixed from the
   first snapshot. In the implementation the record of a running protocol has a start time, no
   end time and no `completedNormally`, and fails the implementation's own validation.
3. **The text and the implementation share no class or property URI, and the text does not say
   which properties own their value (LABOP-4 and LABOP-5, sections 3.2, 2.2, 3.5).** Section 3.2
   gives the namespaces `http://bioprotocols.org/labop/v1#` and `…/uml/v251#`; the
   implementation writes `http://bioprotocols.org/labop#` and `…/uml#` (68 typed objects in the
   test run, none in the namespaces of the text). The rules on child URLs and on what a document
   must contain depend on "composite" properties, but every one of the 69 association arrows in
   the diagram sources is drawn as a plain reference; the implementation takes the answer (36
   owning properties) from its ontology file.

The other major defects: the property "prov:type" that must name the executed behaviour does
not exist, and the implementation writes no such value (LABOP-3); "dimensions MUST be identical"
for masks and sample data whose values are strings of undecided format, which the
implementation does not check (LABOP-6); the list of TopLevel classes contradicts the
derivations and examples (LABOP-7); decision nodes depend on a guard property that the text
does not define and the implementation uses (LABOP-8).

**What could not be tested.**

- Divergence between implementations: there is only one.
- 19 of the 28 minor defects: editorial, or nothing an implementation could do differently.
- The two disjointness defects (LABOP-9, 10): the published ontology states no disjointness, so
  no reasoner run applies.
- The rule on required parameter values on a real run (LABOP-24).
- The converters (Autoprotocol, Opentrons, Markdown), `labop-check` and the editor `laboped`.
- The full `lake build` and `AuditAxioms.lean` of the whole library were not rerun; only the
  LabOP module was built and its namespace checked for axioms.

**Where things are.** Lean: `LeanSemanticWeb/Specs/LabOp/`. Coverage: `coverage/labop.md`.
Defects with passages, theorems and evidence: `defects/labop.md`. Test scripts, commands and
raw outputs: `tests/labop/`. Sources and scripts: `labop/` (the clones in `labop/upstream/` are
not committed; `labop/README.md` gives the commits). The existing results, tables and README
counts were not changed; two module lists (`LeanSemanticWeb/Specs.lean`, `AuditAxioms.lean`)
each gained the LabOP lines.
