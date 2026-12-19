# COMMANDS (batch c18). W=., HOME=$W/home, TMPDIR=$W/tmp. S=<work>
Tools: rdflib 7.6.0 + pyoxigraph 0.5.14 ($S/newdefects/sparql-query/venv), Apache Jena 6.3.0 (jars $S/newdefects/new-dol-geo/geo/lib), owlrl 7.6.2 (newdefects/new-map-rules/v),
Saxon-HE 12.5 ($S/retest/b3/saxon/libs), lxml 6.2.1 / libxml2 2.14.6 (newdefects/rules/v), Xerces-J 2.12.2 (newdefects/ext-rules/jars), HermiT (jar bundled in owlready2 0.51, retest/c2/v),
RMLMapper 8.1.0-r380 (newdefects/rdb/tools), url-normalize 4.0.0, rfc3986 2.0.0, w3lib 2.6.0, yarl 1.25.1, furl 2.1.4 (venv $W/pv), node v20.19.2 (WHATWG URL), Python 3.12 re, JDK 21 java.util.regex.
PROV-DC (O23/O25/O27/O29): queries extracted verbatim from the document (cases/prov), repaired copies in cases/prov-fixed.
  python newdefects/sparql-query/runners/run_py.py rdflib|oxigraph cases/prov ; java -cp "jcls:geo/lib/*" RunJena cases/prov   (parse errors)
  ./run3.sh <id> <query.rq> <data.ttl>   (rdflib, pyoxigraph, Jena CONSTRUCT, N-Triples out)
  O29: python src/rdfs_owlrl.py cases/o29/data.ttl cases/o29/<v>.ttl ; java RdfsJena (Jena RDFS inference)
POWDER: ./chain.sh <id> <input.xml>  = stage 1 (W3C powder2powderS.xsl without include, Saxon XSLT 2.0) then stage 2 (W3C powderBase2powderS.xsl) in Saxon and in libxslt (lxml).
  O9 also regex checks (src/rx.xq via Saxon Query, src/rx.py); O11 src/o11.py <tool>, node src/o11.js; O14 XsdVal (Xerces) and src/xsdval.py (libxml2) with powder.local.xsd + wdrb-stub.xsd (stand-in for the POWDER-BASE schema, not available offline);
  O15 src/o15prep.py, src/rqsel.py, RunC (SELECT); O17 java -cp HermiT.jar org.semanticweb.HermiT.cli.CommandLine -c cases/o17/X.ofn ; O23/O25 java Rx, src/rxlist.py, Saxon fn:matches.
RML: java -Xmx2g -jar rmlmapper-8.1.0-r380-all.jar -m cases/rml/<case>.rml.ttl -s nquads  (run in cases/rml)
Note: I mistakenly started one `find /` (cancelled by task id after it ran <2 min, no output used).
