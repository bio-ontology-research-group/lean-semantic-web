#!/bin/bash
# usage: run.sh <ontology file> [hermit|openllet]
DATA=$DATA/semweb-audit-scratch; D=$DATA/newdefects/rules
J=$DATA/vocabularies/wild/jars
export TMPDIR=$D/tmp
java -Xmx2g -Djava.io.tmpdir=$TMPDIR -cp $D/java:$J/robot.jar:$J/openllet-dist-2.6.5.jar SProbe "$@" 2>&1 | grep -v "^SLF4J\|^log4j\|^WARNING\|^[A-Z][a-z][a-z] [0-9]"
