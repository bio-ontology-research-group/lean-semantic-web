# Commands, batch c38 (all LinkML; ids LINKML-O14 ... LINKML-X1)

Tools (reused read-only from an earlier round): venv `newdefects/new-linkml/venv` under
<work>/: linkml 1.12.1, linkml-runtime 1.12.1, rdflib 7.6.0,
jsonschema 4.26.0, pydantic 2.14.4, python 3.12. Nothing installed. Only one LinkML implementation
(Python reference); different generators/validators of it are listed separately.

Environment for every run (`run.sh`): HOME=work/home, TMPDIR=work/tmp, JAVA_TOOL_OPTIONS with
-Djava.io.tmpdir and -Xmx2g (unused; no Java tool), PATH=venv/bin. No network access used.
Spec text: full/linkml/src/*.md. Inputs in `cases/<case>/`, outputs in `outputs/<id>.<tool>.txt`.
Run as `. ./run.sh; cd cases/<dir>` then:

- O28, O29 (cases/ex): `python ../../t28.py person.yaml person_fixed.yaml`; `gen-pydantic person.yaml`;
  `linkml-lint person.yaml`; `gen-owl|gen-jsonld-context|gen-shacl person_fixed.yaml` (parse gen-owl Turtle with rdflib).
- O14 (cases/o14): `linkml-validate -s <s>.yaml -C C data_*.yaml`; `gen-json-schema`; `gen-pydantic`; `linkml-lint capital.yaml`; SchemaView.all_types.
- O15 (cases/o15): `linkml-validate -s s.yaml -C C d.yaml`; `linkml-lint s.yaml`; `gen-json-schema s.yaml`; `gen-owl s.yaml`; `gen-shacl s.yaml`.
- O17 (cases/o17): `gen-shacl`, SchemaView.get_type, `linkml-lint` on s_uri.yaml and s_type_uri.yaml; metamodel meta.yaml via SchemaView.
- O27 (cases/o27): `linkml-lint s_refs.yaml`; `gen-shacl s_refs.yaml`; python snippet on metamodel/SchemaView (see output).
- O33 (cases/o33): `linkml-validate -s s.yaml -C C d_*.yaml|d_exp.json`; `gen-python s.yaml` then yaml_loader/json_loader.
- O38 (cases/o38): `linkml-lint`, SchemaView.class_induced_slots, `gen-json-schema` on printed.yaml and attributes.yaml.
- O40 (cases/o40): `linkml-validate -s s.yaml -C Container{,3} *.json`; `gen-python` + json_loader.
- O43 (cases/o43): `gen-jsonld-context s.yaml`; rdflib parse of d.json + context as json-ld; `linkml-convert -s s.yaml -C Person -t ttl d.json`.
- O45 (cases/o45): `linkml-validate`, `linkml-lint`, SchemaView.induced_slot, `gen-owl`, `gen-pydantic`, `gen-json-schema`.
- O46: grep in the installed linkml/linkml-runtime for a functional-syntax parser, list loaders; `cargo search` failed (no toolchain configured).
- O47 (cases/o47): `linkml-lint`, `linkml-validate -s <case>.yaml -C C d*.yaml`, `gen-json-schema` for slot_int, slot_dec, slot_date, type_int.
- X1 (cases/x1): `python run.py` (linkml_runtime.utils.eval_utils.eval_expr).
