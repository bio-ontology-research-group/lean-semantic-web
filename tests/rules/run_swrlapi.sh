#!/bin/bash
# SWRLAPI 2.1.4 + Drools 7.74.1 (OWL API 4.5.29), Maven-resolved dependencies
DATA=$DATA/semweb-audit-scratch; D=$DATA/newdefects/rules
export TMPDIR=$D/tmp
java -Xmx2g -Dmvel2.disable.jit=true -Ddrools.dump.dir=$D/tmp -Djava.io.tmpdir=$TMPDIR -cp "$D/java:$D/mvn/swrlapi/libs/*" SwrlApiProbe "$@" 2>&1 | grep -v "^SLF4J\|^log4j\|^WARNING\|^[A-Z][a-z][a-z] [0-9]\|^Picked up\|^SLF4J"
