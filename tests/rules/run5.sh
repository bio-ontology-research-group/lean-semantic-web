#!/bin/bash
# OWL API 5.5.1 + Openllet 2.6.5 with Maven-resolved dependencies
DATA=$DATA/semweb-audit-scratch; D=$DATA/newdefects/rules
export TMPDIR=$D/tmp
java -Xmx2g -Djava.io.tmpdir=$TMPDIR -cp "$D/java5:$D/mvn/libs/*" SProbe "$@" 2>&1 | grep -v "^SLF4J\|^log4j\|^WARNING\|^[A-Z][a-z][a-z] [0-9]\|^Picked up"
