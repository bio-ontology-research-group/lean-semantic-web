# Commands (batch c16). Work dir = this directory; HOME=$W/home, TMPDIR=$W/tmp for every run.
Local web server (random port, stopped at the end): python3 srv.py $PORT $W/www  (serves GRDDL test material copied from full/grddl/src/tests with the W3C hosts rewritten to 127.0.0.1:$PORT; embeddedRDF.xsl replaced by a local copy so no online service is used)
GRDDL (only GRDDL processor installable: Raptor 2.0.16, /usr/bin/rapper):  rapper -i grddl -o ntriples http://127.0.0.1:$PORT/<path>
  GRDDL-O3: www/o3/a/doc.html; GRDDL-O4: www/o4/doc.html; GRDDL-O7: www/td/loopx; GRDDL-O8: www/o8/xhtmlWithBaseElement; GRDDL-O10: www/td/two-transforms and www/td/sq2.xml
GRDDL-O1: lxml 6.2.1 (libxml2 2.14.6) in newdefects/rules/v; elementpath 4.8.0 in newdefects/rdb/venv; Saxon-HE 12.5 net.sf.saxon.Query "-qs:count(<xpath>)" -s:cases/GRDDL-O1.html
GRDDL-O7: lxml XSLT (libxslt 1.1.43) and java -cp Saxon-HE-12.5.jar net.sf.saxon.Transform -s:cases/GRDDL-O7.loopx.xml -xsl:cases/GRDDL-O7.loopy.xsl
RDFa: ./run3.sh <id> <case.html>  -> bin/pyrdfa.sh (pyRdfa3 3.6.5), bin/js.sh (rdfa-streaming-parser 3.1.0), bin/rb.sh (rdf-rdfa 3.3.0); tools from newdefects/rdfa
Turtle: rapper -i turtle; rdflib 7.6.0 (retest/b2/bin/rdflib_ttl.py); node cases/n3parse.js (N3.js 2.13.12)
OWL 2 RL: venv v (pip: reasonable 0.4.4, owlrl 7.6.2, rdflib 7.6.0): v/bin/python -I cases/NMRX-3.py {owlrl|reasonable}; cases/NMRX-7.py; cases/GRDDL-O5.py
Output JSON: python3 build.py (copies verbatim lines from outputs/ into ../lean-semantic-web-site/defectdata/tests/c16.json)
