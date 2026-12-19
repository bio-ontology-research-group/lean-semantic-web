# Commands (batch c37, group new-linkml)

Tools (reused read-only, nothing installed): venv `V=<work>/newdefects/new-linkml/venv/bin`
with linkml 1.12.1, linkml-runtime 1.12.1, pydantic 2.14.4, rdflib 7.6.0, jsonschema 4.26.0, Python 3.12.
Environment (`env.sh`): HOME=$W/home, TMPDIR=$W/tmp, PYTHONDONTWRITEBYTECODE=1, PYTHONWARNINGS=ignore,
JAVA_TOOL_OPTIONS=-Djava.io.tmpdir=$W/tmp -Xmx2g (no Java tool used). No network used. $W = this directory.
Run from `cases/`; outputs in `outputs/<id>.<tool>.txt`.

- NLML-1: `gen-python n1_ident.yaml > ../tmp/mn1.py`, `gen-pydantic n1_ident.yaml > ../tmp/mn1p.py`; `python n1_run.py <module>`.
- NLML-14: `python n14_run.py` (Jsonschema, Pydantic, RecommendedSlots plugins on n14_checks.yaml / n14_data.yaml); `python n14_run2.py` (abstract class).
- NLML-23: `linkml-validate -s n23_{slot_inlined,slot_notinlined,class_inlined}.yaml -C Container n23_data_{ref,obj}.yaml`;
  `gen-json-schema`; SchemaView.induced_slot; `gen-pydantic` then `Container.model_validate`.
- LINKML-O7: `linkml-validate -s o7_dotted.yaml -C Person o7_data{,_nested}.yaml`; SchemaView; `gen-json-schema`, `gen-python` (then `import`), `gen-pydantic`.
- LINKML-O8: `gen-python o8_{enum,string}.yaml`; `python o8_run.py <module>`; `linkml-validate`; `gen-pydantic`.
- LINKML-O12: `python o12_run.py`, `linkml-lint`, `gen-json-schema`, `gen-python`, `gen-pydantic` on o12_{yaml_form,functional_form}.yaml
  (the YAML form's `...` elisions were filled in minimally; the functional form was transcribed as printed: Person slots id,name,height,age,knows,job; defined slots id,name,occupation,date_of_birth,knows).
- LINKML-O13: `python o13_run.py o13_prefix_{noslash,slash}.yaml`; `gen-owl` + rdflib; `gen-jsonld-context` then `python o13_jsonld.py ctx.json` (rdflib JSON-LD parser).
  (The import of linkml:types was dropped there because types.yaml redefines `schema:` with a slash and masks the test.)
- NLML-2, NLML-21, LINKML-O1/O2/O3/O4/O9: untestable; evidence of absent implementation: `outputs/untestable-search.linkml.txt` (grep of the linkml and linkml-runtime sources).
- Final JSON built by `mk_out.py` from the saved output files.
