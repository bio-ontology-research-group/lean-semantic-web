#!/bin/bash
# Reproduces every run of the NVOCB audit. Usage: DATA=/path/to/root bash run_all.sh
# Needs: java 21, python venv with rdflib+owlrl+pyshacl (SHACL_VENV), ROBOT 1.9.11 jar (contains OWL API 4.5.x, HermiT 1.4.x, ELK 0.5, JFact, Whelk),
#        Openllet 2.6.5 jar + OWL API 5.1.20 + commons-rdf etc. (for the Openllet runs), network access to w3.org for fetching.
set -u
DATA=${DATA:-$DATA}
W=$DATA/semweb-audit-scratch
WORK=$W/newdefects/vocab2
S=$(cd "$(dirname "$0")" && pwd)
OUT=$S/out; mkdir -p $OUT $WORK/cur $WORK/tmp $WORK/java $WORK/java5
PY=$W/shacl/venv/bin/python           # rdflib 7.6.0, owlrl 7.6.2, pyshacl 0.40.2
J=$W/vocabularies/wild/jars           # robot.jar, openllet-dist-2.6.5.jar
P=$W/newdefects/owl-profiles          # owlapi-distribution-5.1.20.jar and lib/*.jar
export TMPDIR=$WORK/tmp
LIB=$(ls $P/lib/*.jar | tr '\n' ':')
[ -f $WORK/java/Tool.class ] || javac -cp $J/robot.jar:$J/openllet-dist-2.6.5.jar -d $WORK/java $S/Tool.java
[ -f $WORK/java5/Tool.class ] || javac -cp $J/openllet-dist-2.6.5.jar:$P/jars/owlapi-distribution-5.1.20.jar:${LIB}$J/robot.jar -d $WORK/java5 $S/Tool.java
# reasoner front ends: j4 = OWL API 4 (HermiT, ELK, JFact, Whelk via ROBOT jar); j5 = OWL API 5 (Openllet)
j4() { java -Xmx2g -Djava.io.tmpdir=$TMPDIR -cp $WORK/java:$J/robot.jar:$J/openllet-dist-2.6.5.jar Tool "$@" 2>&1 | grep -v "^SLF4J\|WARN\|^log4j" | sed "s#$DATA#\$DATA#g"; }
j5() { java -Xmx2g -Djava.io.tmpdir=$TMPDIR -cp $WORK/java5:$J/openllet-dist-2.6.5.jar:$P/jars/owlapi-distribution-5.1.20.jar:${LIB}$J/robot.jar Tool "$@" 2>&1 | grep -v "^SLF4J\|WARN\|^log4j" | sed "s#$DATA#\$DATA#g"; }
M() { out=$1; shift; $PY -I $S/merge.py $WORK/tmp/$out "$@" >/dev/null; }

# ---- fetch the served files (2026-12-10) ----
cd $WORK/cur
f() { [ -s "$2" ] || curl -sL -H "Accept: text/turtle" -o "$2" "$1"; }
f http://www.w3.org/ns/sosa/ sosa.ttl; f http://www.w3.org/ns/ssn/ ssn.ttl; f http://www.w3.org/ns/ssn/systems/ ssnsys.ttl
f http://www.w3.org/ns/sosa/sampling/ sampling.ttl; f https://www.w3.org/ns/ssn/dul dul.ttl; f https://www.w3.org/2017/01/ssn-ssnx/ ssnx.ttl
f https://www.w3.org/ns/sosa/oboe oboe.ttl; f https://www.w3.org/ns/org org.ttl; f https://www.w3.org/ns/dcat dcat.ttl
[ -s oboe-core.owl ] || curl -sL -o oboe-core.owl http://ecoinformatics.org/oboe/oboe.1.0/oboe-core.owl
[ -s DUL.owl ] || curl -sL -o DUL.owl http://www.ontologydesignpatterns.org/ont/dul/DUL.owl
[ -s prov-o.owl ] || cp $W/vocabularies/src/prov-o.owl prov-o.owl
sha256sum *.ttl *.owl | sed "s#$DATA#\$DATA#g" > $OUT/served-file-checksums.txt

# ---- NVOCB-1: SSN + OBOE alignment (non-simple property in cardinality restriction) ----
M o1.ttl sosa.ttl ssn.ttl oboe.ttl oboe-core.owl $S/nvocb1-oboe-data.ttl
M o2.ttl sosa.ttl oboe.ttl oboe-core.owl
M c1.ttl sosa.ttl ssn.ttl $S/nvocb1-control-data.ttl
j4 --prof $WORK/tmp/o1.ttl > $OUT/nvocb1-profile-ssn+oboe.txt
j4 --prof $WORK/tmp/o2.ttl > $OUT/nvocb1-profile-sosa+oboe-no-ssn.txt
for r in hermit jfact elk whelk; do j4 --reasoner $r --types $WORK/tmp/o1.ttl > $OUT/nvocb1-$r-ssn+oboe.txt; done
j5 --reasoner openllet $WORK/tmp/o1.ttl > $OUT/nvocb1-openllet-ssn+oboe.txt
for r in hermit jfact elk whelk; do j4 --reasoner $r $WORK/tmp/o2.ttl > $OUT/nvocb1-$r-sosa+oboe-no-ssn.txt; done
for r in hermit jfact elk whelk; do j4 --reasoner $r $WORK/tmp/c1.ttl > $OUT/nvocb1-control-two-features-$r.txt; done
j5 --reasoner openllet $WORK/tmp/c1.ttl > $OUT/nvocb1-control-two-features-openllet.txt
# 2023 editor's draft (w3c/sdw-sosa-ssn, gh-pages): same chain, cardinality now inside the alignment
ED=https://raw.githubusercontent.com/w3c/sdw-sosa-ssn/gh-pages/ssn/rdf/ontology
mkdir -p $WORK/ed; for x in core/sosa core/sosa-common core/sosa-observation core/sosa-actuation core/sosa-sampling alignments/sosa-oboe; do [ -s $WORK/ed/$(basename $x).ttl ] || curl -sL -o $WORK/ed/$(basename $x).ttl $ED/$x.ttl; done
(cd $WORK/ed; M ed1.ttl sosa.ttl sosa-common.ttl sosa-observation.ttl sosa-actuation.ttl sosa-sampling.ttl sosa-oboe.ttl $WORK/cur/oboe-core.owl)
j4 --prof $WORK/tmp/ed1.ttl > $OUT/nvocb1-ED2023-profile.txt
for r in hermit elk; do j4 --reasoner $r $WORK/tmp/ed1.ttl > $OUT/nvocb1-ED2023-$r.txt; done
j5 --reasoner openllet $WORK/tmp/ed1.ttl > $OUT/nvocb1-ED2023-openllet.txt

# ---- NVOCB-2: SSNX chain printed in 6.2.3 ----
M ssnxC.ttl ssnx.ttl ssnsys.ttl ssn.ttl sosa.ttl dul.ttl DUL.owl sampling.ttl
M ssnxD.ttl ssnx.ttl ssnsys.ttl ssn.ttl sosa.ttl dul.ttl DUL.owl sampling.ttl $S/nvocb2-ssnx-chain-patch.ttl
M ssnxE.ttl ssnx.ttl ssnsys.ttl ssn.ttl sosa.ttl dul.ttl DUL.owl sampling.ttl $S/nvocb8-survivalrange-patch.ttl
j4 --prof $WORK/tmp/ssnxC.ttl > $OUT/nvocb2-profile-served-ssnx-closure.txt
j4 --prof $WORK/tmp/ssnxD.ttl > $OUT/nvocb2-profile-ssnx-closure+printed-chain.txt
for r in hermit elk whelk; do j4 --reasoner $r --unsat $WORK/tmp/ssnxC.ttl > $OUT/nvocb2-$r-served.txt; j4 --reasoner $r --unsat $WORK/tmp/ssnxD.ttl > $OUT/nvocb2-$r-with-chain.txt; j4 --reasoner $r --unsat $WORK/tmp/ssnxE.ttl > $OUT/nvocb8-$r-with-survivalrange-row.txt; done
# ---- NVOCB-3: equivalence with a non-simple property in a cardinality restriction (control) ----
for r in hermit jfact elk; do j4 --prof --reasoner $r $S/nvocb3-equiv-nonsimple.ttl > $OUT/nvocb3-$r.txt; done
j5 --reasoner openllet $S/nvocb3-equiv-nonsimple.ttl > $OUT/nvocb3-openllet.txt
# ---- NVOCB-4: DUL alignment import closure without SSN ----
M dulalone.ttl dul.ttl DUL.owl sampling.ttl sosa.ttl
M dulfull.ttl dul.ttl DUL.owl sampling.ttl sosa.ttl ssn.ttl
j4 --prof $WORK/tmp/dulalone.ttl > $OUT/nvocb4-profile-dul-import-closure.txt
j4 --prof $WORK/tmp/dulfull.ttl > $OUT/nvocb4-profile-dul-with-ssn.txt
# ---- NVOCB-10: System with operating range ----
M sys.ttl sosa.ttl ssn.ttl ssnsys.ttl $S/nvocb10-system-range.ttl
for r in hermit elk whelk jfact; do j4 --reasoner $r --types $WORK/tmp/sys.ttl > $OUT/nvocb10-$r.txt; done
j5 --reasoner openllet $WORK/tmp/sys.ttl > $OUT/nvocb10-openllet.txt

# ---- ORG ----
$PY -I $S/nvocb-org1-docreading.py $WORK/cur/org.ttl $WORK/tmp/org-doc.ttl
for d in nvocb-org1-nested nvocb-org1-gld-validation-sample; do
  M org-$d.ttl $WORK/cur/org.ttl $S/$d.ttl; M orgdoc-$d.ttl $WORK/tmp/org-doc.ttl $S/$d.ttl
  for v in org orgdoc; do for r in hermit elk whelk jfact; do j4 --reasoner $r --types $WORK/tmp/$v-$d.ttl > $OUT/nvocb-org1-$d-$v-$r.txt; done; done
done
(cd $WORK/cur; $PY -I $S/nvocb-org1-closure.py org.ttl $S/nvocb-org1-gld-validation-sample.ttl > $OUT/nvocb-org1-closure-sample-served.txt 2>&1
 $PY -I $S/nvocb-org1-closure.py $WORK/tmp/org-doc.ttl $S/nvocb-org1-gld-validation-sample.ttl > $OUT/nvocb-org1-closure-sample-docreading.txt 2>&1
 $PY -I $S/nvocb-org1-closure.py org.ttl $S/nvocb-org1-nested.ttl > $OUT/nvocb-org1-closure-nested-served.txt 2>&1)

# ---- DCAT ----
DE=https://raw.githubusercontent.com/w3c/dx-dcat/gh-pages/TR/rdf/dcat3.ttl
[ -s $WORK/ed/dx-dcat3.ttl ] || curl -sL -o $WORK/ed/dx-dcat3.ttl $DE
for v in served:$WORK/cur/dcat.ttl fixed:$WORK/ed/dx-dcat3.ttl; do n=${v%%:*}; fl=${v#*:}
  M d12-$n.ttl $fl $S/nvocb-dcat12-record.ttl; M d12b-$n.ttl $fl $S/nvocb-dcat12-twotopics.ttl
  for r in hermit elk whelk; do j4 --reasoner $r --sat http://example.org/RecordWithoutTopic $WORK/tmp/d12-$n.ttl > $OUT/nvocb-dcat12-notopic-$n-$r.txt; done
  j5 --reasoner openllet --sat http://example.org/RecordWithoutTopic $WORK/tmp/d12-$n.ttl > $OUT/nvocb-dcat12-notopic-$n-openllet.txt
  for r in hermit elk whelk; do j4 --reasoner $r $WORK/tmp/d12b-$n.ttl > $OUT/nvocb-dcat12-twotopics-$n-$r.txt; done
  j5 --reasoner openllet $WORK/tmp/d12b-$n.ttl > $OUT/nvocb-dcat12-twotopics-$n-openllet.txt
done
for d in double decimal-control; do M d14-$d.ttl $WORK/cur/dcat.ttl $S/nvocb-dcat14-$d.ttl
  for r in hermit jfact elk whelk; do j4 --reasoner $r $WORK/tmp/d14-$d.ttl > $OUT/nvocb-dcat14-$d-$r.txt; done
  j5 --reasoner openllet $WORK/tmp/d14-$d.ttl > $OUT/nvocb-dcat14-$d-openllet.txt; done
mkdir -p $WORK/dcatap; [ -s $WORK/dcatap/dcat-ap-SHACL.ttl ] || curl -sL -o $WORK/dcatap/dcat-ap-SHACL.ttl https://raw.githubusercontent.com/SEMICeu/DCAT-AP/master/releases/3.0.1/shacl/dcat-ap-SHACL.ttl
for d in double decimal-control; do $W/shacl/venv/bin/pyshacl -s $WORK/dcatap/dcat-ap-SHACL.ttl -f human $S/nvocb-dcat14-$d.ttl 2>&1 | sed "s#$DATA#\$DATA#g" > $OUT/nvocb-dcat14-$d-pyshacl-dcat-ap-3.0.1.txt; done
$PY -I -c "
import rdflib
g=rdflib.Graph(); g.parse('$S/nvocb-dcat14-plain-number.jsonld',format='json-ld')
for t in g: print(t)" > $OUT/nvocb-dcat14-jsonld-number-to-double.txt
M d9-file.ttl $WORK/cur/dcat.ttl $WORK/cur/prov-o.owl $S/nvocb-dcat9-example54.ttl
M d9-doc.ttl $WORK/cur/dcat.ttl $WORK/cur/prov-o.owl $S/nvocb-dcat9-doc-statements.ttl $S/nvocb-dcat9-example54.ttl
M d9b-file.ttl $WORK/cur/dcat.ttl $WORK/cur/prov-o.owl $S/nvocb-dcat9-example53.ttl
M d9b-doc.ttl $WORK/cur/dcat.ttl $WORK/cur/prov-o.owl $S/nvocb-dcat9-doc-statements.ttl $S/nvocb-dcat9-example53.ttl
for v in file doc; do for r in hermit whelk elk; do j4 --reasoner $r --types $WORK/tmp/d9-$v.ttl > $OUT/nvocb-dcat9-example54-$v-$r.txt; done
  j4 --reasoner hermit --types --props --supers http://www.w3.org/ns/dcat#Relationship $WORK/tmp/d9b-$v.ttl > $OUT/nvocb-dcat9-example53-$v-hermit.txt; done
M d10-file.ttl $WORK/cur/dcat.ttl $S/nvocb-dcat10-inseries.ttl; M d10-doc.ttl $WORK/cur/dcat.ttl $S/nvocb-dcat10-doc-statement.ttl $S/nvocb-dcat10-inseries.ttl
for v in file doc; do for r in hermit whelk; do j4 --reasoner $r --types $WORK/tmp/d10-$v.ttl > $OUT/nvocb-dcat10-$v-$r.txt; done; done
j4 --prof $WORK/cur/dcat.ttl | cut -c1-200 > $OUT/nvocb-dcat-served-file-profile.txt
echo finished > $OUT/DONE
