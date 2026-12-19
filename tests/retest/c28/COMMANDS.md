# Commands, batch c28 (run 2026-12-19). All with HOME=work/home, TMPDIR=work/tmp, JAVA_TOOL_OPTIONS=-Xmx2g -Djava.io.tmpdir=work/tmp.
Work dir = <scratch>/retest/c28; scripts/env.sh sets the tool paths. Tools reused read-only from earlier rounds:
Jena riot 6.3.0, pyoxigraph 0.5.14 (rdf-model/wild/venv), rdflib 7.6.0 (newdefects/data-web/venv), N3.js 2.13.12 (rdf-model/wild/js),
rapper 2.0.16 (system), RDF4J 5.1.3 jars (rdf-semantics/wild/r4j/lib), eyereasoner 21.1.28 (rif/wild/npm), eyeling 2.35.31, hdt-java 3.0.10.
Turtle family:  scripts/all_nt.sh <ID> nt|nq|ttl|trig cases/<files>      -> outputs/<ID>.<tool>.txt  (riot --syntax=.. --output=ntriples|nquads; scripts/oxi.py; scripts/rdflib_p.py; scripts/n3js.mjs; rapper -i turtle|ntriples -o ntriples)
RDF/XML:        scripts/run_xml.sh <ID> cases/<files>                    (riot --syntax=rdfxml; oxi_xml.py; rdflib_xml.py; rapper -i rdfxml)
O18:            scripts/oxi_dt.py (pyoxigraph datatype/direction); Jena: sparql --data F --query cases/RDF12-SYNTAX-O18.q.rq
O13:            java -cp "jena lib/*:java" Rdfs cases/RDF12-SYNTAX-O13.data.ttl ; java -cp "r4j lib/*:java" R4j cases/RDF12-SYNTAX-O13.data.ttl
NRDX-9:         (cd eye && node eye_run.mjs cases/NRDX-9.shadow.n3) ; (cd eyeling && node node_modules/eyeling/eyeling.js cases/NRDX-9.shadow.n3)
HDT:            hdt-java-package-3.0.10/bin/rdf2hdt.sh -rdftype ntriples cases/HDT-O2.example1.nt hdt/ex1.hdt ; hdt2rdf.sh hdt/ex1.hdt hdt/ex1.back.nt ; strings -n 4 hdt/ex1.hdt | head -3
NRDX-5, 6, 10, 22, HDT-O5/O10/O11: untestable (reasons in the JSON); the media-type search was: unzip -p <each hdt-*.jar> | grep -a -c "octetstream\|plain/text"  -> 0 in all four.
