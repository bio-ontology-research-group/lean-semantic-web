# Batch b1 (NRDFM-6 7 11 20 27-31 33-36 39 41-45), run 2026-12-12. WORK = this directory, TMPDIR=$WORK/tmp.
Tools reused (not modified), under $DATA/semweb-audit-scratch:
- rdf-model/wild/venv: rdflib 7.2.1, pyoxigraph 0.5.14; rdf-model/wild/rdf4j/lib: RDF4J 5.1.4; rdf-model/wild/jena/ex/apache-jena-6.3.0: Jena 6.3.0 (riot, arq, infer);
  newdefects/owl-rdf/venv: owlrl 7.6.2 (rdflib 7.6.0); system rapper 2.0.16;
  newdefects/rdf-more/venv: saxonche 13.1.1 (SaxonC-HE 13.1), elementpath 5.1.4, xmlschema 4.3.2, lxml 6.2.1 (libxml2 2.14.6).
Installed here from Maven Central (lib/, lib10/, lib11/): rdf4j-sail-inferencer 5.1.4, xercesImpl 2.12.2 (XSD 1.0), xercesImpl-xsd11 2.12-beta-r1667115 (Xerces-J 2.11.0 XSD 1.1 beta)
  + org.eclipse.wst.xml.xpath2.processor 1.1.5, java-cup 10k, icu4j 4.6, xml-apis 1.4.01, xml-resolver 1.2.
All Java runs: JAVA_TOOL_OPTIONS=-Xmx2g. Sources in src/, inputs in cases/, full outputs in outputs/<id>.<tool>.txt.

## RDFS (NRDFM-6, 7)  [W=semweb-audit-scratch, J=$W/rdf-model/wild/jena/ex/apache-jena-6.3.0]
javac -d src -cp "$W/rdf-model/wild/rdf4j/lib/*:lib/*" src/Rdfs4j.java ; javac -d src -cp "$J/lib/*" src/JenaRdfs.java
$J/bin/infer --rdfs=cases/dummy_vocab.ttl cases/NRDFM-N.ttl                        -> outputs/NRDFM-N.jena.txt
java -cp "src:$J/lib/*" JenaRdfs cases/NRDFM-N.ttl default|full                    -> outputs/NRDFM-N.jena-default.txt / jena-full.txt
$W/newdefects/owl-rdf/venv/bin/python -I src/rdfs_owlrl.py cases/NRDFM-N.ttl       -> outputs/NRDFM-N.owlrl.txt
java -cp "src:$W/rdf-model/wild/rdf4j/lib/*:lib/*" Rdfs4j cases/NRDFM-N.ttl        -> outputs/NRDFM-N.rdf4j.txt
## RDF/XML (NRDFM-11, 20), base http://base.example/doc
$W/rdf-model/wild/venv/bin/python -I src/rdfxml_rdflib.py|rdfxml_oxi.py cases/NRDFM-N.rdf ; java -cp "src:..rdf4j lib:lib/*" RioX cases/NRDFM-N.rdf
$J/bin/riot --base=http://base.example/doc --syntax=rdfxml --output=ntriples cases/NRDFM-N.rdf ; rapper -q -i rdfxml -o ntriples cases/NRDFM-N.rdf http://base.example/doc
## XSD value tests (NRDFM-27..31, 33..36, 39, 42 lexical cases in cases/NRDFM-N.txt, lines "type|lexical" or "xp|XPath expression")
venv(rdf-more)/bin/python -I src/vals_saxon.py|vals_ep.py cases/NRDFM-N.txt ; venv(wild)/bin/python -I src/vals_rdflib.py cases/NRDFM-N.txt
java -cp "src:rdf4j lib:lib/*" ValsRdf4j cases/NRDFM-N.txt ; src/vals_jena.sh cases/NRDFM-N.txt   (arq SPARQL: STR(xsd:T("lex")) cast, and typed literal)
python3 -I src/xsd_literal.py 27|28|29|30   -> outputs/NRDFM-N.literal.txt  (my literal transcription of the printed algorithms, NOT a product)
## XSD schema tests (NRDFM-41..45; schemas cases/xsd/<id><letter>.xsd with instances in .inst)
venv(rdf-more)/bin/python -I src/sch_py.py xmlschema11|lxml <id>
java -cp "src:lib11/*" SchX <id> "<label>" org.apache.xerces.jaxp.validation.XMLSchema11Factory   -> outputs/NRDFM-<id>.xerces11.txt
java -cp "src:lib10/*" SchX <id> "<label>" org.apache.xerces.jaxp.validation.XMLSchemaFactory     -> outputs/NRDFM-<id>.xerces10.txt
