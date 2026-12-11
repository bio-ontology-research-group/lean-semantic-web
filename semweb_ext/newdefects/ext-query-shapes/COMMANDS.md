# Commands (run 2026-12-11)

$DATA = $DATA (local), $REPO = $DATA/owl2verify-semweb. Tools installed by earlier audits, reused read-only:
X = $DATA/semweb-audit-scratch/newdefects/shex, W = $DATA/semweb-audit-scratch/newdefects/sparql-query,
SW = $DATA/semweb-audit-scratch/shacl/wild.

## ShExC grammar probes (shexc/)
`DATA=$X ./shexc/run_parse.sh` parses every shexc/*.shex with
- shex.js `$X/npm/node_modules/.bin/shex-to-json f.shex` (@shexjs/cli 1.0.0-alpha.33, node v20.19.2)
- PyShExC `$X/venv/bin/python -c 'from pyshexc.parser_impl.generate_shexj import parse; ...'` (PyShExC 0.10.3.post1)
- rudof `$X/bin/rudof shex -s f.shex -r shexj` (rudof 0.3.45)
- shex-s `java -Xmx1g -cp $(cat $X/bin/shexs.cp) es.weso.shexs.Main schema --schema f.shex --method json`
  (es.weso shexs_3 0.2.33; prints only "shape labels: ...", so it shows acceptance/rejection only)
Raw outputs: shexc/raw/<tool>_<case>.txt (last line rc=<exit code>).
51-base-hash.shex was run by hand with the same three commands (shex-s not run).

## ShEx validation (shexc-validate/)
`DATA=$X ./shexc-validate/run.sh` (copy of semweb_ext/newdefects/shex/run.sh): shex.js, PyShEx 0.9.0,
rudof, shex-s, PyShEx head; results in shexc-validate/results.tsv, raw in */raw/. The "literal" and
"intended" columns of results.tsv are my placeholders and carry no meaning for these two cases; the
expected outcome is stated in the report.

## SPARQL (sparql/ cases, sparql-out/ outputs)
Runners of the earlier audit in $W/runners (each loads <name>.ttl, runs <name>.rq or .ru):
- Jena ARQ 6.3.0: `java -Xmx1g -cp ".:$JENA/lib/*" RunJena $REPO/semweb_ext/newdefects/ext-query-shapes/sparql`
- RDF4J 5.3.2: `java -Xmx1g -cp ".:$RDF4J/lib/*" RunRdf4j <dir>`
- rdflib 7.6.0 / pyoxigraph 0.5.14: `$W/venv/bin/python -I run_py.py rdflib|oxigraph <dir>`
- Comunica query-sparql-rdfjs-lite 5.5.1: `node run.mjs <dir>` with node v22.24.0
  ($DATA/semweb-audit-scratch/sparql-query/wild/nodebin/.../node-linux-x64/bin/node)

## SHACL (shacl/)
- O22: SHACL-SHACL (Appendix C, $REPO/semweb_ext/newdefects/shacl/shacl-shacl.ttl) as shapes,
  o22-*-shapes.ttl as data: pySHACL 0.40.2 `pyshacl -s shacl-shacl.ttl -df turtle -sf turtle f`,
  Jena `shacl validate --shapes shacl-shacl.ttl --data f` (6.3.0), TopBraid 1.5.0 (`TB2` driver),
  rdf-validate-shacl 0.7.0 (`shsh_nd.mjs`). Output o22-shsh-out.txt.
- O20: `DATA=$DATA bash $REPO/semweb_ext/newdefects/shacl/run_all.sh o20-uniquelang-shapes.ttl o20-uniquelang-data.ttl`
  (pySHACL, Jena, TopBraid, Corese 4.6.2) plus rdf-validate-shacl; output o20-out.txt.

## Spec texts and trackers
Live documents fetched 2026-12-11 into $DATA/semweb-audit-scratch/newdefects/ext-query-shapes/live
(ShEx 2.1 at shex.io identical byte for byte to the saved copy; SPARQL 1.2 Query, Update and Federated
EDs; SHACL 1.2 Core ED). shexTest v2.1.0 tarball from codeload.github.com. Issue lists by
`gh issue list -R <repo> --state all`; the shexSpec/spec issues cited are saved in evidence/.
