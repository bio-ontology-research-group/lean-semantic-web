#!/bin/sh
# usage: run_owlapi.sh 4|5 parse|write file   ($DATA = $DATA)
# OWL API 4.5.29 = the copy inside ROBOT 1.9.11; OWL API 5.5.1 = distribution jar ahead of robot.jar
# (robot.jar supplies guava etc.; rdf4j 5.1.3 jars and commons-rdf-api 0.5.0 placed first for OWL API 5)
D=$DATA/semweb-audit-scratch; J=$D/newdefects/owl-rdf/java
if [ "$1" = 4 ]; then
  CP=$J/o4:$D/owl-rdf-based/wild/dl/robot.jar
else
  CP=$J/o5:$D/owl-rdf-based/wild/dl/owlapi-distribution-5.5.1.jar:$D/newdefects/owl-rdf/jars/commons-rdf-api-0.5.0.jar:$D/sparql-entailment/wild/rdf4jlib/*:$D/owl-rdf-based/wild/dl/robot.jar
fi
shift
java -Xmx2g -cp "$CP" OwlProbe "$@" 2>>$D/newdefects/owl-rdf/tmp/owlapi.err
