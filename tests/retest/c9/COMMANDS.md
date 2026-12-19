# c9 commands (work dir = this directory; TMPDIR=./tmp)
Tools: ProvToolbox 2.5.0 (jars in ../b17/tools/provtb/lib; validator jars ../c6/tools/pv/lib), prov (python) 3.3.1 and rdflib 7.6.0
(venv of an earlier round: newdefects/ext-vocab/venv), Apache Jena ARQ 3.13.1 (newdefects/owl-core/jena), OWL API 4.5.29 + HermiT 1.4.5.456 (robot.jar 1.9.11 driver Tool).
- PROV-N-O1,3,4,6,7,8,9,11,24: `run/pv.sh cases/<id>.*.provn > outputs/<id>.provtoolbox.txt` (java/Conv.java) and `run/pp.sh cases/<id>.*.provn > outputs/<id>.prov-py.txt` (run/pp.py)
- PROV-N-O25, O26: `java -Xmx1g -cp "java:../c6/java:../c6/tools/pv/lib/*" Pv cases/<file>` -> outputs/<id>.provtoolbox-validation.txt
- VOID-DQV-O1: run/o1.py (rdflib), arq --data cases/VOID-DQV-O1.{printed,fixed}.ttl --query cases/q_void_o1.rq
- VOID-DQV-O2: run/o2.py, arq with cases/VOID-DQV-O2.q_*.rq
- VOID-DQV-O4: run/o4.py; Tool --prof --reasoner hermit <void file> cases/VOID-DQV-O4.data.ttl (DUMP=uriRegexPattern)
- VOID-DQV-O8: run/o8.py, arq with cases/VOID-DQV-O8.q_*.rq
- JSON: python3 run/build.py (copies lines verbatim from outputs/)
- PROV-N-O14, O18, VOID-DQV-O3: untestable, no run.
