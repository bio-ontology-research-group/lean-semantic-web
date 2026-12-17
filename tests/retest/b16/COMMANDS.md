# Commands, batch b16 (run from this directory; TMPDIR=./tmp)
Tools: pyshacl 0.40.2 (`$DATA/shacl/venv/bin/pyshacl`), Jena SHACL 6.3.0 (`$DATA/rif/wild/jars/apache-jena-6.3.0/bin/shacl`, JVM_ARGS=-Xmx2g),
odrl-evaluator 0.6.0 (npm, in odrl/), pyodre 1.0.6 (pip, venv pyodre-venv), OWL API 4.5.29 HermiT 1.4.5.456 / JFact 4.0.4 (ROBOT jar), owlrl 7.6.2 + rdflib 7.6.0.
Shapes are the saved DCAT-AP 3.0.0 files (cases/html_shacl_*.ttl, cases/shacl_dcat-ap-SHACL.ttl).
- DCAT-AP: `./run.sh <label> <shapes> <data>` (pyshacl -m and Jena shacl validate), e.g.
  O15-a html_shacl_shapes.ttl o15_data.ttl; O15-b ... o15_data_dctversion.ttl; O15-c shacl_dcat-ap-SHACL.ttl o15_data.ttl;
  O16 html_shacl_shapes.ttl o16_data.ttl; O19-a html_shacl_deprecateduris.ttl o19_data.ttl; O19-b o19_deprecateduris_maxcount0.ttl o19_data.ttl;
  O23-{mdr,depr,both} (mdr-vocabularies shape / deprecateduris / o23_mdr_plus_deprecated.ttl) o23_data.ttl;
  O5-{range,official}-{o5_untyped,o5_typed_variant,doc} (html_shacl_range.ttl / shacl_dcat-ap-SHACL.ttl).
- ODRL: `cd odrl; [MULTI=1] node run_eval.js <policy.ttl> <resource> <action> <assignee>` (policies in cases/odrl); `pyodre-venv/bin/python -I run_pyodre.py cases/odrl/<x>.jsonld`.
- PROV-DC O6: `java -Xmx2g -cp <Ent.class dir>:robot.jar Ent {hermit|jfact} cases/o6_axioms.ttl -- "op ..."`; `python -I run_o6_owlrl.py cases/o6_axioms.ttl`.
