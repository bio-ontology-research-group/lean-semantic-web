#!/bin/bash
# usage: run.sh file.ttl... [--ask S|P|O ...]   ($DATA must point to the disk holding semweb-audit-scratch)
# Chk (java/Chk.java) is compiled into $S/newdefects/vocab1/cls; time-served.ttl, prov-o.ttl, gregorian.ttl are the W3C-served files (fetched 2026-12-10).
S=$DATA/semweb-audit-scratch
W=$S/vocabularies/wild; N=$S/newdefects/vocab1
CP="$HOME/minimize/hermit_cp/*:$W/jars/openllet-dist-2.6.5.jar:$W/jars/jaxb-api-2.3.1.jar:$W/jars/javax.activation-api-1.2.0.jar:$N/cls"
export TMPDIR=$N/tmp
java -Xmx2g -Xss4m -cp "$CP" Chk "$@" 2>&1 | grep -v SLF4J | sed "s#$S#\$DATA/semweb-audit-scratch#g"
