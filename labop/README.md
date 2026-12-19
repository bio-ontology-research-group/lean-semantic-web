# LabOP audit: sources and scripts

Target: the Laboratory Open Protocol language (LabOP, formerly PAML), <https://github.com/Bioprotocols>.

`upstream/` holds clones of the repositories below. It is not committed (see `.gitignore`);
recreate it with `git clone https://github.com/Bioprotocols/<name>` and `git checkout <commit>`.

| Repository | Commit | Date | Used for |
|---|---|---|---|
| `labop-specification` | `8bde3ce7d1961efc13588809a54a4c9d6ec70206` | 2023-01-16 | the specification (LaTeX source of "LabOP Version 1.0.0-alpha") |
| `labop` | `2e2bd88150c71a440771fd369f40295dfd622324` | 2024-01-02 | reference implementation (Python package `labop` 1.0a2, with the ontology files it loads) |
| `container-ontology` | `e699f03d13f858606484e097f15f9f71f36e34d6` | 2022-10-21 | dependency of `labop` |
| `labop-check` | `46f6d03ea015dc3ae7097d33bf85b6e9141ef314` | 2023-01-15 | looked at, not used |

The specification is the document that `labop.tex` builds: `purpose.tex` (§1), `vocabulary.tex`
(§2), `sbolImports.tex` (§3), `umlDataModel.tex` (§4), `labopDataModel.tex` (§5),
`serialization.tex` (§6). `dataModel.tex` and `umlImports.tex` are in the repository but not
included by `labop.tex`, and were not translated.

Files here:

- `scripts/extract_spec.py`: reads §4 and §5 and writes `spec-model.json` (63 classes, 79
  property statements: parent, specializations, REQUIRED/OPTIONAL, one/many, value/reference,
  type).
- `scripts/gen_tables.py`: writes `LeanSemanticWeb/Specs/LabOp/Tables.lean` from that file.
- `spec-model.json`: the extracted tables.
- `scratch/`: the `#eval` file used while writing the defect statements and the axiom check
  restricted to this module.

Where the results are: Lean in `LeanSemanticWeb/Specs/LabOp/`, coverage in
`coverage/labop.md`, defects in `defects/labop.md`, tests in `tests/labop/`, summary in
`LABOP-SUMMARY.md`.
