# Commands for batch b3 (work dir = this directory; TMPDIR=$PWD/tmp)
Tools (installed earlier under $DATA/semweb-audit-scratch/newdefects/rules, ext-rules and rif/wild/jars):
OWL API 4.5.29 + HermiT 1.4.5.456 (run.sh), OWL API 5.5.1 + Openllet 2.6.5 (run5.sh), SWRLAPI 2.1.4 + Drools 7.74.1 (SwrlApiProbe), Apache Jena 6.3.0,
lxml 6.2.1 (libxml2), Xerces 2.12.2 (XV), clipspy 1.0.6 (CLIPS). New in ./v (python venv): rdflib 7.6.0, pyoxigraph 0.5.14, elementpath 5.1.4. New in ./saxon: Saxon-HE 12.5 (Maven). sqlite 3.50.4 (python3 stdlib).
No RIF engine exists in pip, npm, Maven or gem registries (searched: pip names pyrif/rif-bld/FuXi/riftr, npm rif*, Maven search for rif/iris-rif); the only "pyRIF" on PyPI is an unrelated protein-docking package.
## Commands (all outputs in outputs/<id>.<tool>.txt)
NRULE-1:  python lxv.py BLDRule.xsd doc_*.rif (libxml2); java XV xerces BLDRule.xsd doc_*.rif  [cases/nrule1/]
NRULE-14: v/bin/python cases/NRULE-14.clips.py ; java DroolsNotExists (cases/java, classpath swrlapi/libs)
NRULE-28: v/bin/python cases/rdfl2.py cases/NRULE-28.ttl cases/NRULE-28.rq ; cases/oxi2.py ; arq --data ... --query ... ; sqlite3 via python
NRULE-73: run.sh / run5.sh cases/NRULE-73.<case>.{owl,ofn} ; lxv.py / XV xerces on cases/n73xml/reduced.xsd (reduced schema, see comment in file)
NRULE-78: SwrlApiProbe, run5.sh openllet, run.sh hermit on cases/NRULE-78.*.ofn
XRULE-21: run.sh hermit, run5.sh openllet on cases/XRULE-21.*.ofn
XRULE-22: run.sh hermit, run5.sh openllet, SwrlApiProbe on cases/XRULE-22.*.ofn
XRULE-24: arq --query cases/XRULE-24.rq --results=TSV ; cases/rdfl.py ; cases/oxi.py
XRULE-34: arq ; cases/rdfl.py ; cases/oxi.py ; java net.sf.saxon.Query -q:cases/XRULE-34.xq ; elementpath select ; lxml xpath
XRULE-39: java net.sf.saxon.Query -q:cases/XRULE-39.xq -now:2020-01-01T00:00:00+05:00 (and Z) ; v/bin/python cases/xrule39_ep.py
XRULE-43: java -cp tmp/j:jena/lib/* V cases/x43/merged.ttl (cases/x43/V.java, Jena OWL/OWLMini/OWLMicro reasoners validate())
