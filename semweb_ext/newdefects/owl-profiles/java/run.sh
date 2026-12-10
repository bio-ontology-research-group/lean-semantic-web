#!/bin/bash
# usage: run.sh PROFILE files...   (runs PC.java against several OWL API versions; DATA must be set)
D=$DATA/semweb-audit-scratch/newdefects/owl-profiles
export TMPDIR=$D/tmp
cd "$(dirname "$0")"
for v in 3.5.7 4.0.2 4.5.29 5.1.20 5.5.1; do
  CP="$D/deps/$v/lib/*"
  mkdir -p $D/cls/$v; [ -f $D/cls/$v/PC.class ] || javac -nowarn -cp "$CP" -d $D/cls/$v PC.java 2>&1 | grep -v '^Note'
  echo "== OWL API $v"
  java -Xmx2g --add-opens java.base/java.lang=ALL-UNNAMED -cp "$CP:$D/cls/$v" PC "$@" 2>&1 | grep -v -i "^SLF4J\|WARN\|log4j"
done
