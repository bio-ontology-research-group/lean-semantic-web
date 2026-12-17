# Commands (batch b11). Work dir: this directory; TMPDIR=work/tmp. Outputs in outputs/, inputs in cases/.
Installs reused (no new installs): Hets 0.108.0 ($S/newdefects/new-dol-geo/runhets.sh), Jena GeoSPARQL 6.3.0 + RDF4J 5.3.1 jars ($S/newdefects/new-dol-geo/{geo,rdf4j}/lib),
pyRdfa3 3.6.5 / rdfa-streaming-parser 3.1.0 / rdf-rdfa 3.3.0 (wrappers $S/retest/b2/bin), owlrl 7.6.2 (venv $S/newdefects/new-map-rules/v), ROBOT 1.9.11 (HermiT 1.4.5.456), Saxon-HE 12.5, lxml 6.2.1. $S=$DATA/semweb-audit-scratch
No newer Hets exists (0.108.0 is the newest tag of spechub/Hets); no other open-source DOL tool found (Ontohub is Hets-based).
GEOSPARQL-O13: java -cp "$S/newdefects/new-dol-geo/jcls:$S/newdefects/new-dol-geo/geo/lib/*" JenaGeo cases/O13-queries.rq (and cases/O13-srid.rq); javac src/O13R4.java; java -cp "jcls4:$S/.../rdf4j/lib/*" O13R4
GEOSPARQL-O9: JenaGeo cases/O9-queries.rq ; java -cp "jcls4:rdf4j/lib/*" O9R4 cases/O9-cases.tsv (RDF4J functions + JTS DE-9IM matrix)
NDG-2/3/5/6: cd cases/dol; ./run.sh <file>.dol -o th,pp.dol  (Hets with 60 s timeout; library names must not contain '-')
HTML-RDFA-O10: pyrdfa.sh / js.sh <file> <contentType> / rb.sh <file> html5|xhtml1 over cases/rdfa/*
OWL-RL-RIF-O11: python -I src/rl.py cases/rl/*.ttl (owlrl); java -jar robot.jar reason --reasoner HermiT --input cases/rl/X.ttl; Jena OWL reasoner (src/JenaVal.java, outputs/OWL-RL-RIF-O11.jena-owl.txt) validates everything as valid, even controls, so it was not used
POWDER-O21: java -cp "saxon/*" net.sf.saxon.Transform -s:cases/powder/X.xml -xsl:cases/powder/powderBase2powderS.xsl ; python -I cases/powder/run_lxml.py
