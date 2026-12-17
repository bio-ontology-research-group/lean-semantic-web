# Batch b5 commands (run 2026-12-12)
W = $DATA/semweb-audit-scratch ; B = $W/retest/b5 ; TMPDIR=$B/tmp for everything. Inputs in cases/, raw outputs in outputs/<id>.<tool>.txt, builder of the JSON: tools/build.py.

## SHACL (SHACL-4, NSH-1, 2, 4, 8, 15, 17)
tools/shacl.sh <id> shapes.ttl data.ttl runs, one after the other: pySHACL 0.40.2 (`$W/shacl/wild/py/v/bin/pyshacl -s S -df turtle -sf turtle -f turtle D`), Jena SHACL 6.3.0 (`shacl validate --shapes S --data D`), TopBraid SHACL 1.5.0 (class TB2 of the earlier audit), Corese 4.6.2 (`corese-command-4.6.2-standalone.jar validate -i D -s S`), rdf-validate-shacl 0.7.0 (js/rvs.mjs).
NSH-1 extra: grep of the installed pySHACL package and the Jena/TopBraid jars for the two component names (outputs/NSH-1.vocab-grep.txt).
NSH-2c extra: Jena `arq --data NSH-2c-data.ttl --query NSH-2c-literal.rq` and `NSH-2c-fixed.rq`.
NSH-8: five repeats of the same pySHACL/Jena command (outputs/NSH-8.*-repeat.txt).
NSH-15 extra: `pyshacl -m -s NSH-15-shapes.ttl ...`; Jena `shacl validate --shapes SHACL-SHACL-appendixC.ttl --data NSH-15-{shapes,data}.ttl`.

## ShEx (NSHEX-15, NSHEX-27); tools of the earlier audit under $W/newdefects/shex
shex.js 1.0.0-alpha.33 `shex-validate -x S -d D -n N -s SHAPE [--extension @shexjs/extension-test]`; PyShEx 0.9.0 and git head 1a28604 `shexeval D S -fn N -s SHAPE`; rudof 0.3.45 `shex-validate -s S -n <N> -l <SHAPE> D`; shex-s 0.2.33 `es.weso.shexs.Main validate --schema S --data D --shapeMap M`.

## SPARQL (SPARQLQUERY-7, 10, XQS-1, NSUE-21)
Runners of the earlier audit ($W/newdefects/sparql-query/runners): RunJena (Jena 6.3.0), RunRdf4j (RDF4J 5.3.2), run_py.py rdflib (7.6.0) / oxigraph (pyoxigraph 0.5.14), Comunica 5.5.1 run.mjs, each on a cases directory (cases/sq, cases/xqs1, cases/ent21).
XQS-1: Fuseki 6.3.0 started as `java -Xmx1g -jar fuseki-server.jar --localhost --port 38551 --mem --update /ds`, data loaded by curl POST, stopped by pid afterwards.
Algebra printing: Jena `qparse --print=op`, rdflib `pprintAlgebra`.

## Entailment (XQS-10, NSUE-14, 17, 19)
Openllet 2.6.5 jars fetched with Maven into tools/openllet/lib (pom in tools/openllet); tools/ent/RunQ.java (modes plain, owlmicro, openllet); Ent14Jena/Ent14Rdf4j/ent14_owlrl.py (owlrl 7.6.2); CanonJena/CanonRdf4j/canon_rdflib.py.

## Service descriptions (NSPP-31)
rdflib-endpoint 0.6.3 and Oxigraph server 0.5.14 (ports 38553, 38552) with the seed.trig of the earlier audit; GET with Accept text/turtle; both stopped by pid.

## Not run
SE-3: no RIF Core entailment engine available (untestable).
