# Commands (run 2026-12-11)

DATA=$DATA (local data disk). W=$DATA/semweb-audit-scratch/newdefects/sparql-query (tools installed
by the earlier audit, reused read-only), S=$DATA/semweb-audit-scratch/newdefects/sparql-forms
(this audit's scratch: compiled classes, npm packages, fetched specs and trackers).
JENA=$DATA/semweb-audit-scratch/sparql-query/wild/jena/apache-jena-6.3.0,
RDF4J=$W/rdf4j/eclipse-rdf4j-5.3.2, NODE22=$DATA/semweb-audit-scratch/sparql-query/wild/nodebin/node_modules/node/bin/node.

Tools: Apache Jena 6.3.0, Eclipse RDF4J 5.3.2 (OpenJDK 21.0.11), rdflib 7.6.0 and pyoxigraph 0.5.14
(Python 3.12 venv $W/venv), Comunica @comunica/query-sparql-rdfjs-lite 5.5.1 (Node 22.24.0),
sparqljson-parse 3.3.0 and sparqlxml-parse 3.3.0 (the result parsers of the Comunica family,
installed with `npm install sparqljson-parse sparqlxml-parse` into $S/js), JDK built-in XML Schema
validator (`javax.xml.validation`).

## Queries (cases/, cases2/, cases3/)

The runners in runners/ are copies of the earlier audit's runners (RunJena.java, RunRdf4j.java,
run_py.py, run.mjs). Each loads <name>.ttl into an empty in-memory store and runs <name>.rq.

    cd $W/runners
    java -Xmx1g -cp ".:$JENA/lib/*"  RunJena  cases   > outputs/q_jena.txt
    java -Xmx1g -cp ".:$RDF4J/lib/*" RunRdf4j cases | grep -E '^[a-z0-9_A-Z-]+\.r[qu]: ' > outputs/q_rdf4j.txt
    $W/venv/bin/python -I run_py.py rdflib   cases > outputs/q_rdflib.txt
    $W/venv/bin/python -I run_py.py oxigraph cases > outputs/q_oxigraph.txt
    cd $W/comunica && $NODE22 run.mjs cases > outputs/q_comunica.txt

cases2/ (spec example 9.4) -> outputs/q03_all.txt; cases3/ (errata-query-17) -> outputs/q12_all.txt;
same commands.

FROM with an unobtainable graph, Jena command line (no --data, so FROM is retrieved):

    $JENA/bin/sparql --query cases/qf11a_from_missing.rq     -> outputs/q11_jena_cli.txt
    $W/venv/bin/python -I runners/rdflib_from.py cases/qf11a_from_missing.rq cases/qf11b_fromnamed_missing.rq
                                                            -> outputs/q11_rdflib_dataset.txt

SERVICE translation (Federated 3.1, 3.2.1):

    $JENA/bin/qparse --print=op --file cases_fed/fq01_321.rq ; rdflib prepareQuery + pprintAlgebra
                                                            -> outputs/fq01_algebra.txt

## Result-format readers (results/, results2/)

    javac -proc:none -d $S/classes/jena  -cp "$JENA/lib/*"  runners/ResJena.java
    javac -proc:none -d $S/classes/rdf4j -cp "$RDF4J/lib/*" runners/ResRdf4j.java
    java -Xmx1g -cp "$S/classes/jena:$JENA/lib/*"   ResJena  read results  > outputs/res_read_jena.txt
    java -Xmx1g -cp "$S/classes/rdf4j:$RDF4J/lib/*" ResRdf4j read results  > outputs/res_read_rdf4j.txt
    $W/venv/bin/python -I runners/res_py.py rdflib   results > outputs/res_read_rdflib.txt
    $W/venv/bin/python -I runners/res_py.py oxigraph results > outputs/res_read_oxigraph.txt
    $NODE22 runners/res_js.mjs $S/js/node_modules results     > outputs/res_read_js.txt
    (results2/: all four Java/Python readers -> outputs/res2_read_all.txt)

Schema validation against the deployed https://www.w3.org/2007/SPARQL/result.xsd (fetched
2026-12-11, copy results/live_result.xsd); results/schema_ns2007/ are the test documents with the
namespace replaced by the schema's target namespace:

    javac -d $S/classes/xsd runners/XsdValidate.java
    java -cp $S/classes/xsd XsdValidate results/live_result.xsd output.srx output2.srx results/x01_ns2007.srx results/schema_ns2007/*.srx
                                                            -> outputs/xsd_validation.txt
(output.srx, output2.srx: the W3C example files, https://www.w3.org/2009/sparql/xml-results/)

## Result-format writers (writers/)

    java -Xmx1g -cp "$S/classes/jena:$JENA/lib/*"   ResJena  write writers/terms.ttl writers/terms.rq tsv|csv
    java -Xmx1g -cp "$S/classes/rdf4j:$RDF4J/lib/*" ResRdf4j write writers/terms.ttl writers/terms.rq tsv|csv
    $W/venv/bin/python -I runners/write_py.py rdflib|oxigraph writers/terms.ttl writers/terms.rq tsv|csv
    (also zero_vars.rq and one_var_unbound.rq on empty.ttl, and terms_str.rq) -> outputs/w_<tool>_<query>.<fmt>
RDF4J debug log lines were removed from the w_rdf4j_* files with grep -v.

## Field check

    curl -H "Accept: application/sparql-results+json" --get --data-urlencode \
      'query=SELECT ?x WHERE { VALUES ?x { 1 } }' https://dbpedia.org/sparql
                                                            -> outputs/field_dbpedia_virtuoso_json.txt
    (server header: Virtuoso/08.03.3334)
