#!/bin/bash
# usage: run.sh file [formatClass3 formatClass45 outprefix]  -- runs Load.java on five OWL API versions
# DATA must be set to the data root (parent of semweb-audit-scratch); jars from the owl-profiles audit
D=$DATA/semweb-audit-scratch/newdefects/owl-profiles
C=$DATA/semweb-audit-scratch/newdefects/owl-syntax/cls
export TMPDIR=$DATA/semweb-audit-scratch/newdefects/owl-syntax/tmp
J="$(cd "$(dirname "$0")"; pwd)"
f="$1"
for v in ${VERSIONS:-3.5.7 4.0.2 4.5.29 5.1.20 5.5.1}; do
  CP="$D/deps/$v/lib/*"
  mkdir -p $C/$v; [ -f $C/$v/Load.class ] || javac -nowarn -cp "$CP" -d $C/$v $J/Load.java 2>&1 | grep -v '^Note'
  echo "== OWL API $v : $(basename $f)"
  if [ -n "$2" ]; then case $v in 3.*) F=$2;; *) F=$3;; esac; OUT=("$F" "$4.$v"); else OUT=(); fi
  INFMT="$INFMT" INPARSER="$INPARSER" java -Xmx1g --add-opens java.base/java.lang=ALL-UNNAMED -cp "$CP:$C/$v" Load "$f" "${OUT[@]}" 2>&1 | grep -v -i "^SLF4J\|log4j"
done
