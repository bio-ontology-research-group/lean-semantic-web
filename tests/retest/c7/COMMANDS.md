# Batch c7 commands (run 2026-12-19)
W=<work>; work dir = $W/retest/c7; TMPDIR=work/tmp. Inputs in cases/, raw outputs in outputs/<id>.<tool>.txt, JSON builder tools/build.py.
Tools: odrl-evaluator 0.6.0 (npm, in tools/node_modules; eyereasoner 19.0.1; runner tools/run_eval.cjs policy.ttl request.json currentTime|none, env DROP=<predicate suffix> removes a request triple),
pySHACL 0.40.2, Apache Jena 6.3.0 (shacl, arq, riot) and arq 3.13.1, TopBraid SHACL 1.5.0 (class TB2), rdflib 7.6.0, Raptor rapper 2.0.16.
SHACL runs: tools/shacl.sh <id> shapes.ttl data.ttl (pySHACL, Jena SHACL, TopBraid in turn).
DCAT-AP-O3: arq/rdflib SPARQL (cases/DCAT-AP-O3.q.rq) on cases/dcat-ap-SHACL.ttl; pySHACL on DCAT-AP-O3.data.ttl.
DCAT-AP-O7/O8/O11/O12: tools/shacl.sh with cases/mdr-vocabularies.shape.ttl and cases/O7|O8|O11|O12.data.ttl.
DCAT-AP-O9: riot --validate, rdflib parse, rapper -i turtle -c on cases/ex/*.ttl.  DCAT-AP-O13: arq / rdflib with cases/DCAT-AP-O13.q.rq.
DCAT-AP-O17: tools/shacl.sh with cases/html_shapes.ttl and O17.data.ttl; arq count with cases/O17.q.rq.  DCAT-AP-O25: shapes_range_merged.ttl and O25.data.ttl.
DCAT-AP-O22: not testable (remote vocabulary).
ODRL-O4/O12/O13/O14/O567: node tools/run_eval.cjs with cases/ODRL-*.policy.ttl and cases/ODRL-*.request.json.
ODRL-O15: evaluator (full reports outputs/*full-*.ttl, summary via tools/summ.py), arq 6.3.0 and 3.13.1, rdflib on cases/ODRL-SEMANTICS-O15.q.rq.
