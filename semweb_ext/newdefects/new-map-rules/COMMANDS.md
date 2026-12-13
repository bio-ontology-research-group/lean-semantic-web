# Commands (group new-map-rules, id prefix NMRX)

$DATA = <scratch>. Work dir for installs: $DATA/newdefects/new-map-rules (python venv `v`: owlrl 7.6.2, rdflib 7.6.0;
downloaded spec sources in `dl/`, 12 Dec 2026). Reused tools: RMLMapper 8.1.0-r380 (`$DATA/newdefects/rdb/tools/`), morph-kgc 2.10.0 (venv `$DATA/newdefects/rdb/venv`),
elementpath 4.8.0 (same venv), lxml 6.2.1 / libxml2 2.14.6 (`$DATA/newdefects/rules/v`), Xerces-J 2.12.2 (`$DATA/newdefects/ext-rules/jars`), Saxon-HE 12.5 (`$DATA/retest/b3/saxon/libs`),
pyRdfa3 3.6.5 / rdfa-streaming-parser 3.1.0 / rdf-rdfa 3.3.0 / microdata-rdf-streaming-parser 3.1.0 (`$DATA/newdefects/rdfa`, wrappers in `$DATA/retest/b2/bin`), rdf-microdata 3.3.0 (gem, could not run: needs racc), JDK 21.0.11, Python 3.12.12.

RMLMapper (all RML entries), run in cases/:  java -Xmx2g -jar rmlmapper-8.1.0-r380-all.jar -m <case>.rml.ttl -s nquads > ../outputs/<case>.rmlmapper.txt 2>&1
  cases: NMRX-1 (Obs 1), NMRX-2 (Obs 2), NMRX-3, 3b, 3c (Obs 3), NMRX-9, 9b (Obs 9), NMRX-13, 13b (Obs 13), NMRX-22, 22c (Obs 22)
morph-kgc: python -m morph_kgc morph9.ini  /  morph13.ini  (number_of_processes = 1, because fork fails with "Cannot allocate memory")
RIF group: python NMRX-8.py (owlrl), NMRX-24.py (rdflib on prov-o.ttl), NMRX-28.py (owlrl); no RIF engine exists to install.
POWDER: reference stylesheet http://www.w3.org/2007/powder/powder2powderS.xsl (stage 1 only, include removed: powder2base.local.xsl)
  java -cp Saxon-HE-12.5.jar:xmlresolver-5.2.2.jar:xmlresolver-5.2.2-data.jar net.sf.saxon.Transform -s:NMRX-P.powder.xml -xsl:powder2base.local.xsl -o:../outputs/NMRX-P.powder2base.saxon.xml
  java ... net.sf.saxon.Query -q:powder_eval.xq   (raw regexes)  and  -q:powder_eval_repaired.xq '!method=text'  (backslash dropped before : / # @ &)
  python powder_eval_elementpath.py (elementpath, raw regexes); XsdRe.java (Xerces RegularExpression option "X"); powder_xsd.py (libxml2 pattern facet); powder_xpath.py
RDFa: wrappers pyrdfa.sh, js.sh, rb.sh of $DATA/retest/b2/bin on cases/NMRX-rdfa2.html and NMRX-rdfa3.xhtml
Microdata: node md_js.js cases/NMRX-md14.html (NODE_PATH = $DATA/newdefects/rdfa/node/node_modules); ruby md_rb.rb failed (racc missing), outputs/NMRX-md*.rdf-microdata.txt are the error logs.
