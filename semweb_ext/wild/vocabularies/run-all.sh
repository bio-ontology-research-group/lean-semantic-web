#!/bin/bash
# Re-runs the vocabularies "in the wild" tests. Needs the scratch tree S (jars, venv, data, SWI-Prolog); not self-contained.
S=/mnt/data2/leechuck/semweb-audit-scratch/vocabularies/wild
cd $S; export TMPDIR=$S/tmp
CP="/home/leechuck/minimize/hermit_cp/*:$S/jars/openllet-dist-2.6.5.jar:$S/jars/jaxb-api-2.3.1.jar:$S/jars/javax.activation-api-1.2.0.jar"
J="java -Xmx2g -Xss4m"
echo "### VOC-2: OWL API profile + reasoners on PROV-O (prov-o.owl, prov-o.ttl, prov.ttl)"
for n in prov-o.owl prov-o.ttl prov.ttl; do echo "-- $n"; $J -cp "java/cls:$CP" Tools data/$n 2>&1 | grep -vE "SLF4J"; done
echo "### VOC-2: entailments through the punned properties (HermiT, Openllet)"; $J -cp "java/cls:$CP" Punn data/prov-o.owl 2>&1 | grep -v SLF4J
echo "### VOC-2: owlready2 control"; venv/bin/python -I java/../or2_ctrl.py $S/data/prov-o.owl 2>&1 | grep -vE "Reparenting|NB|^ +java|Running"
echo "### VOC-3: S27/S46 matrix (OWL API 5.1.9, HermiT 1.4.6, Openllet 2.6.5)"
for pair in "s27 ex26" "s27 ex27" "s27 ex29" "weak27 ex27" "s46 s46d" "s46 s46t"; do set -- $pair; echo "== constraint=$1 data=$2"; $J -cp "java/cls:$CP" S27 data/skos-owl1-dl.rdf $1 $2 2>&1 | grep -vE "SLF4J" | cut -c1-260; done
echo "### VOC-3: skosify 2.3.0"; for f in ex26 ex27 s46-direct s46-trans s46-related; do echo "== $f"; venv/bin/skosify -F turtle -f turtle skosdata/$f.ttl -o /dev/null 2>&1 | grep -E "WARNING: Concepts"; done
echo "### VOC-3: qSKOS 2.0.4 (rc = S27, mc = S46)"; for f in ex26 ex27 s46-direct s46-trans s46-related; do java -Xmx2g -jar jars/qSKOS-cmd.jar analyze -np -c rc,mc -o skosdata/qskos-$f.txt skosdata/$f.ttl >/dev/null 2>&1; echo "== $f"; grep -E "^(Relation|Mapping) Clashes:" skosdata/qskos-$f.txt; done
echo "### VOC-1: Cheney PROV-CONSTRAINTS checker (SWI-Prolog 10.0.0)"
for d in orig swap; do for r in run run2 run3; do echo "== $d $r"; (cd voc1/$d; $S/mm/swi/bin/swipl -q -s checker.pl -s ../$r.pl -g main -t halt 2>&1 | grep -v Warning); done; done
