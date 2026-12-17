#!/bin/bash
# Regenerates out/. DATA=$DATA (scratch with tools), run from this directory.
# Tools (not in the repository): $DATA/semweb-audit-scratch/newdefects/owl-core/{konclude,jena,venv},
#   OWL API 5.1.9 + HermiT 1.4.6 jars in $HOME/minimize/hermit_cp, Openllet 2.6.5 dist jar (+ jaxb-api 2.3.1,
#   javax.activation-api 1.2.0) in $DATA/semweb-audit-scratch/vocabularies/wild/jars,
#   ROBOT 1.9.11 (OWL API 4.5.29, HermiT 1.4.5.456, JFact 4.0.4, ELK 0.6.0) robot.jar in $DATA/semweb-audit-scratch/owl-structural/wild/jars,
#   owlready2 0.51 / owlrl 7.6.2 / rdflib 7.6.0 venv in $DATA/semweb-audit-scratch/owl-profiles/wild/venv.
DATA=${DATA:-$DATA}; S=$DATA/semweb-audit-scratch/newdefects/owl-core
. $S/env.sh     # sets CP5, CP4, R5, R4, TMPDIR
K=$S/konclude/Konclude-v0.7.0-1138-Linux-Docker-Compiled-x64-GCC4.8.4-Static-Qt5.12.10/Binaries/Konclude
CPQ="$S/jena/apache-jena-3.13.1/lib/*:$CP5:$S/clsq"
javac -cp "$CP5" -d $S/cls5 java/Run.java java/Shortcuts.java; javac -cp "$CP4" -d $S/cls4 java/Run.java java/Shortcuts.java
javac -cp "$CPQ" -d $S/clsq java/OpenlletQuery.java
cd inputs
for f in *.ofn; do java -Xmx2g -cp "$CP5" Run $f $R5; done > ../out/owlapi5-hermit146-openllet265.txt 2>&1
for f in *.ofn; do java -Xmx2g -cp "$CP4" Run $f $R4; done > ../out/owlapi4-hermit145-jfact-elk.txt 2>&1
for f in *.ofn; do echo "#### $f"; timeout 20 $K consistency -w 1 -i $f; done > ../out/konclude-0.7.0-1138.txt 2>&1
java -cp "$CP5" Shortcuts; java -cp "$CP4" Shortcuts        # -> ../out/shortcuts-owlapi.txt
$S/venv/bin/python -I ../java/pyparsers.py t8a-owl-prefix-same.ofn t8b-owl-prefix-other.ofn t8c-no-prefix-control.ofn t2-double-inverse.ofn t7-disjoint-duplicate.ofn t1a-topinv-maxcard.ofn
# RDF/XML copies for owlready2 and Openllet-SPARQL-DL: java -jar robot.jar convert -i X.ofn -o $S/rdf/X.owl
$DATA/semweb-audit-scratch/owl-profiles/wild/venv/bin/python -I ../java/or2_run.py $S/rdf/*
$DATA/semweb-audit-scratch/owl-profiles/wild/venv/bin/python -I ../java/or2_bcq.py $S/rdf
$DATA/semweb-audit-scratch/owl-profiles/wild/venv/bin/python -I ../java/owlrl_t7.py t7-disjoint-duplicate.nt
for p in "t3a-anon-assert q3a-ask-bnode" "t3a-anon-assert q3a-select-var" "t3b-exist q3b-ask-bnode" "t3b-exist q3b-ask-var"; do set -- $p
  $K sparqlfile -w 1 -i $1.ofn -s $2.rq -o /dev/stdout
  java -cp "$CPQ" OpenlletQuery $S/rdf/$1.owl $2.rq; java -cp "$CPQ" OpenlletQuery $S/rdf/$1.owl $2.rq false; done
