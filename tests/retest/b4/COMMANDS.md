# COMMANDS (batch b4, run 12 Dec 2026). W = this directory ($DATA/semweb-audit-scratch/retest/b4); TMPDIR=$W/tmp

## LDP servers (NDW-7, 8, 9, 11)
Trellis 0.12.1 (Dropwizard app, resolved with Apache Maven 3.9.9 from Central; PostgreSQL 16.4 from the zonky embedded-postgres binaries jar on port 5544):
  tools/pg/bin/initdb -D tools/pg/pgdata -U trellis -A trust; tools/pg/bin/pg_ctl -D tools/pg/pgdata -o "-p 5544 -k tools/pg/sock -c listen_addresses=127.0.0.1" start
  cd tools/trellis; java -Xmx1g -cp "lib/*" org.trellisldp.dropwizard.app.TrellisApplication server config.yml     (port 8686, no auth)
  cases/ldp/ndw7.sh http://localhost:8686 / ;  cases/ldp/ndw8_9_11.sh http://localhost:8686 /
Fedora Commons 6.5.2 (war on Jetty runner 9.4.54, HashLoginService fedoraAdmin):
  cd tools/fedora; java -Xmx2g -Djava.io.tmpdir=$TMPDIR -Dfcrepo.home=$PWD/data -Dfcrepo.dir=$PWD/data -cp "jetty-runner-9.4.54.v20240208.jar:slf4j-simple-1.7.36.jar" org.eclipse.jetty.runner.Runner --config jetty.xml --port 8787 --path /rest fcrepo-webapp-6.5.2.war
  export CURLAUTH="-u fedoraAdmin:fedoraAdmin" TD= TI= PUTHDR='-H Prefer:handling=lenient;received="minimal"'
  cases/ldp/ndw7.sh http://localhost:8787 /rest/rest/ ;  cases/ldp/ndw8_9_11.sh http://localhost:8787 /rest/rest/
Outputs: outputs/NDW-7.<tool>.txt, outputs/NDW-8-9-11.<tool>.txt (shared by NDW-8, NDW-9, NDW-11).

## NDW-3 (LDP vocabulary), NDW-17 (Data Cube), NDW-20 (IC-0)
PY1=$DATA/semweb-audit-scratch/newdefects/owl-rdf/venv/bin/python   (rdflib 7.6.0, owlrl 7.6.2)
PY2=$DATA/semweb-audit-scratch/newdefects/sparql-query/venv/bin/python   (rdflib 7.6.0, pyoxigraph 0.5.14)
J=$DATA/semweb-audit-scratch/shacl/wild/jars/jena/apache-jena-6.3.0 ; ROBOT=$DATA/semweb-audit-scratch/owl-structural/wild/jars/robot.jar (ROBOT 1.9.11: OWL API, HermiT, JFact, ELK), Java 21 with -Xmx2g
NDW-3 : $PY1 -I cases/ndw3/check.py cases/ndw3/ndw3.ttl > outputs/NDW-3.owlrl.txt ; java -jar $ROBOT convert --input cases/ndw3/ndw3.ttl --format ofn ...; java -jar $ROBOT reason --input cases/ndw3/ndw3.ttl --reasoner hermit ...  > outputs/NDW-3.robot.txt
NDW-17: (cd cases/ndw17) $J/bin/infer --rdfs=vocab-cube.ttl data.ttl > n17.nt ; $J/bin/sparql --data=n17.nt --query=q.rq   (outputs/NDW-17.jena.txt) ; $PY1 -I owlrl17.py (outputs/NDW-17.owlrl.txt) ; $PY2 -I asserted.py (outputs/NDW-17.asserted.txt)
NDW-20: (cd cases/ndw20) javac -cp "$J/lib/*" -d cls Validate.java ; java -cp "cls:$J/lib/*" Validate unknown.ttl illtyped.ttl unknown_range.ttl (Jena 6.3.0 RDFS / OWL-Mini / OWL reasoners, validate()) > outputs/NDW-20.jena.txt ; $PY1 -I owlrl20.py unknown.ttl illtyped.ttl unknown_range.ttl > outputs/NDW-20.owlrl.txt ; java -jar $ROBOT reason --input <case>.ttl --reasoner {hermit,jfact,elk} (outputs/NDW-20.robot.txt)

## NDW-47 (CSVW Model Example 5)
pip venv tools/py/venv: uritemplate 4.2.0, uri-template 1.3.0; npm url-template 3.1.1 (tools/node); gem addressable 2.10.0 (GEM_HOME=.../newdefects/data-web/gems)
  tools/py/venv/bin/python -I cases/ndw47/expand.py ; node cases/ndw47/expand.mjs $PWD/tools/node ; ruby cases/ndw47/expand.rb  > outputs/NDW-47.expand.txt
Real lookup: local HTTP server (cases/ndw47/srv.py, 127.0.0.1:8899, serves cases/ndw47/www with /.well-known/csvm = Example 5 lines), then
  rdf serialize --input-format tabular --output-format ntriples --minimal http://127.0.0.1:8899/south-west/devon.csv  (rdf-tabular 3.3.0) > outputs/NDW-47.rdf-tabular.txt
  (Swirrl csv2rdf 0.7.1 exited with status 1 and no message on the same URL; left out.)

## Annotation / policy group
JSON-LD toRdf (five processors: jsonld.js 9.0.0, PyLD 3.3.0, rdflib 7.6.0 JSON-LD, Ruby json-ld 3.3.2, Titanium 1.7.0): runner copied to tools/jsonld-runners (TMPDIR changed to this directory)
  DATA=$DATA/semweb-audit-scratch bash tools/jsonld-runners/runall.sh cases/nap22 cases/nap43a cases/nap43b cases/nap33_ex20 cases/nap33_ex21 cases/nap33_ctrl_empty cases/nap33_ctrl_perm
  (each case: case.json, ctx.json = saved copy of the published context, input.json; results in cases/<case>/out/<tool>.txt, copied to outputs/NAP-22.*, NAP-43.*)
NAP-33: pyshacl 0.40.2 (rdflib 7.6.0) and Apache Jena SHACL 6.3.0, shapes cases/shapes-poe-shapesv2.ttl (w3c/poe, last commit 2017), data = jsonld.js output
  pyshacl -s cases/shapes-poe-shapesv2.ttl -df nt cases/nap33_<n>/data.nt ; $J/bin/shacl validate --shapes cases/shapes-poe-shapesv2.ttl --data cases/nap33_<n>/data.nt
NAP-24: node cases/nap24/run_assert.js <annot-policy node_modules> <wpt annotation-model dir> <doc> (ajv 8.20.0 + ajv-draft-04 1.0.0 + ajv-formats 3.0.1) and python -I cases/nap24/run_assert.py <wpt annotation-model dir> <docs> (python-jsonschema 4.26.0), assertions 3.3.1-{annotation,body,targ}CreatedValidated.json of web-platform-tests/wpt annotation-model (commit dbdd4cd)
NAP-48: (cd cases/nap48) node run_vcjs_ajv.mjs <node_modules> c-name-*.json (ajv 8.20.0, @digitalbazaar/vc 7.3.0 _checkCredential) ; python -I run_pyjsonschema.py c-name-*.json (python-jsonschema 4.26.0); schemas: w3c/vc-data-model schema files as in the earlier test
NAP-53: (tools/node) node vc1.mjs  (@digitalbazaar/vc 7.3.0 + ed25519-signature-2020 5.4.0) ; node vc2.mjs (did-jwt-vc 5.0.2, did-jwt 9.0.3)
NAP-56: python3 -I cases/nap56/digest.py <annot-policy/live> ; sha256sum on the saved copies (no network access to w3.org during this run; the saved copies were fetched on 11 Dec 2026 by the earlier test)
