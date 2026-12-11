#!/bin/bash
# Reproduces every run of audit/semweb/newdefects/ext-vocab.md (2026-12-11).
# DATA = scratch dir with the earlier audits' tools; W = this report's scratch (venv: rdflib 7.6.0, owlrl 7.6.2, skosify 2.3.0)
DATA=$DATA/semweb-audit-scratch; W=$DATA/newdefects/ext-vocab; SRC=$DATA/full
T4=$DATA/newdefects/vocab2/t.sh    # OWL API 4.5 (robot 1.9.11) + HermiT; prints consistency/types/props
T5=$DATA/newdefects/vocab2/t5.sh   # OWL API 5.1.20 + Openllet 2.6.5
PY=$W/venv/bin/python
cd $(dirname $0)
# XVOC-2 SKOS tag case
for f in skos9-tagcase skos9-control; do java -Xmx2g -jar $DATA/vocabularies/wild/jars/qSKOS-cmd.jar analyze -c ipl -np -o out/$f.qskos.txt $f.ttl; done
$PY -I skos9_check.py skos9-tagcase.ttl skos9-control.ttl > out/skos9-rdflib-skosify.txt
# XVOC-6/7 OWL-Time 5.1 and 5.6 snippets (text from https://www.w3.org/TR/owl-time/, 2022-11-15 CRD)
./parse_all.sh time51-printed.ttl time51-quoted.ttl time56-printed.ttl time56-fixed.ttl > out/time-parse.txt
for f in time56-printed time56-fixed; do $PY -I merge_strip.py $SRC/owl-time/src/time.ttl $f.ttl $W/$f-merged.nt; $T4 --reasoner hermit $W/$f-merged.nt; $T5 --reasoner openllet $W/$f-merged.nt; done
# XVOC-10 SSN examples (extracted from https://www.w3.org/TR/vocab-ssn/ into ssn-examples/)
./parse_summary.sh ssn-examples/*.ttl > out/ssn-examples-parse.txt
# XVOC-11 DUL alignment import: java -jar robot.jar merge --input <served https://www.w3.org/ns/ssn/dul> (follows imports over HTTP)
# XVOC-12 O&M disjoint union on a blank node
for d in sosa17-data sosa17-cover2; do $PY -I merge_strip.py $SRC/sosa-ssn/src/sosa-om.ttl $SRC/sosa-ssn/src/sosa.ttl $d.ttl $W/$d-m.nt; $PY -I merge_strip.py sosa17-om-named-control.ttl $SRC/sosa-ssn/src/sosa.ttl $d.ttl $W/$d-named-m.nt; done
for f in sosa17-data-m sosa17-data-named-m sosa17-cover2-m sosa17-cover2-named-m; do $T4 --reasoner hermit $W/$f.nt; $T5 --reasoner openllet $W/$f.nt; done
# XVOC-14 processingDetails (ISO GOM Specimen.rdf from github.com/ISO-TC211/GOM)
$PY -I merge_strip.py $SRC/sosa-ssn/src/sosa-om.ttl $SRC/sosa-ssn/src/sosa.ttl $W/iso19156-specimen.rdf sosa19-q.ttl $W/sosa19-q-m.nt; $T4 --reasoner hermit $W/sosa19-q-m.nt; $T5 --reasoner openllet $W/sosa19-q-m.nt
# XVOC-15 DCAT Note 6.4.15
$PY -I merge_strip.py $SRC/org-dcat/src/dcat.ttl $SRC/org-dcat/src/ext/prov-o.ttl dcat9-note.ttl $W/dcat9-note.nt; $T4 --reasoner hermit $W/dcat9-note.nt; $T5 --reasoner openllet $W/dcat9-note.nt
# XVOC-17/19/20 DCAT examples (https://www.w3.org/TR/vocab-dcat-3/, prefixes in dcat-examples/PREFIXES.txt)
./parse_summary.sh dcat-examples/*.ttl dcat-examples/*.trig > out/dcat-examples-parse.txt
# XVOC-18 locn:geometry with a WKT literal (LOCN served at http://www.w3.org/ns/locn)
$PY -I merge_strip.py $W/locn.ttl dcat-examples/ex29.ttl $W/dcat29-locn.nt; $PY -I dcat22_owlrl.py $W/dcat29-locn.nt; $T4 --reasoner hermit $W/dcat29-locn.nt; $T5 --reasoner openllet $W/dcat29-locn.nt
# XVOC-22 isVersionOf / specializationOf with and without the PROV-O inverses module
$PY -I merge_strip.py $SRC/org-dcat/src/dcat.ttl $SRC/org-dcat/src/ext/prov-o.ttl dcat26-data.ttl $W/dcat26-noinv.nt
$PY -I merge_strip.py $SRC/org-dcat/src/dcat.ttl $SRC/org-dcat/src/ext/prov-o.ttl $SRC/org-dcat/src/ext/prov-inv.ttl dcat26-data.ttl $W/dcat26-inv.nt
for f in dcat26-noinv dcat26-inv; do $T4 --reasoner hermit --props $W/$f.nt; $PY -I dcat26_owlrl.py $W/$f.nt; done
