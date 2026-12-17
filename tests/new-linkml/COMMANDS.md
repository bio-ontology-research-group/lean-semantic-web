# Commands (group new-linkml, ids NLML-N)

Environment (all under $DATA = <scratch>):

    python3 -m venv $DATA/newdefects/new-linkml/venv
    TMPDIR=$DATA/newdefects/new-linkml/tmp PIP_CACHE_DIR=$DATA/newdefects/new-linkml/cache \
      venv/bin/pip install linkml linkml-runtime      # linkml 1.12.1, linkml-runtime 1.12.1, python 3.12.12
    # cache directory removed afterwards

Run from `cases/` with `V=$DATA/newdefects/new-linkml/venv/bin`:

- NLML-15 (none_of): `$V/linkml-validate -s nlml32_noneof.yaml -C C nlml32_x_{c,a,b}.yaml`;
  `-s nlml32_classlevel.yaml -C D nlml32_d_zz.yaml`; `$V/gen-json-schema nlml32_noneof.yaml`;
  `$V/gen-pydantic nlml32_noneof.yaml > m32.py` then `C(x='a'|'b'|'c')`.
- NLML-16 (DesignatedType): `$V/linkml-validate -s nlml34_designated.yaml -C Organization nlml34_org_<T>.yaml`
  for T in Business Organization Thing Person; `$V/gen-python nlml34_designated.yaml > m34.py`, then
  `yaml_loader.load("nlml34_org_<T>.yaml", target_class=Organization)`.
- NLML-17 (Recommended): `$V/python run35.py nlml35_recommended.yaml nlml35_data_empty.yaml nlml35_data_reqonly.yaml`
- NLML-18, NLML-19: `$V/linkml-validate -s nlml36_nested.yaml -C Person nlml36_{ok,bad_age,bad_nested}.yaml`
- NLML-8: `$V/python run21.py nlml21_uris.yaml`
- NLML-9, 10, 11: `$V/python run22.py nlml22_23_24.yaml`
- NLML-12, 13: `$V/python run25_26.py` (SchemaView.materialize_patterns, induced_enum), `gen-json-schema`/`gen-pydantic nlml26_enum.yaml`
- NLML-4: `$V/python run16.py`; `$V/python run16b.py` (imports `imp/main.yaml`)
- NLML-5, 6: `$V/python run18_19.py` (imports `dup/main.yaml`), `gen-python dup/main.yaml`, `gen-json-schema dup/main.yaml`
- NLML-7: `$V/python run20.py` (imports `imp/main2.yaml`)
- NLML-3: `$V/python run11.py`
- NLML-20: `$V/python run39.py`; `$V/linkml-lint nlml39_*.yaml`
- NLML-22: `gen-python nlml42_enum_rdf.yaml > m42.py`, `rdflib_dumper.dumps(obj, SchemaView(...))`, `gen-jsonld-context`
- Read-only GitHub queries with `gh issue list/view` and `gh pr list/view/diff` on linkml/linkml and linkml/linkml-model.
- Current spec text fetched from raw.githubusercontent.com/linkml/linkml-model/main/linkml_model/model/docs/specification/*.md
  and schema/meta.yaml; all seven files and meta.yaml are byte-identical to the saved copies (12 Dec 2026, last spec commit 79ea85e, 21 Aug 2026).

Raw outputs are in `outputs/<id>.<tool>.txt`. Absolute paths replaced by `$DATA`.
