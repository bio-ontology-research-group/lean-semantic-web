## COMMANDS
Work dir: $DATA/semweb-audit-scratch/retest/b7 ; TMPDIR=$W/tmp ; DATA=$DATA
Entry builders: e_<id>.py (python3, uses h.py) read outputs/ and write entries/<id>.json.

### NOWLS-26
OWL API 4.5.29 and 5.5.1 (jars from semweb-audit-scratch/newdefects/owl-profiles/deps), loader Load.java of the earlier owl-syntax audit:
 for c in NOWLS-26-undeclared NOWLS-26-declared NOWLS-26-attr-undeclared NOWLS-26-attr-declared; do
   VERSIONS="4.5.29 5.5.1" INFMT=org.semanticweb.owlapi.formats.OWLXMLDocumentFormat INPARSER=org.coode.owlapi.owlxmlparser.OWLXMLParser bash .../owl-syntax/java/run.sh cases/$c.owx; done   -> outputs/NOWLS-26.owlapi.txt
py-horned-owl 3.0.0: venv semweb-audit-scratch/newdefects/owl-core/venv, python -I .../owl-syntax/xml/py_tools.py horned cases/NOWLS-26-*.owx -> outputs/NOWLS-26.horned.txt

### NOWLS-37, NOWLS-38 (cases/NOWLS-37-union.*, cases/NOWLS-38-o1.*)
 owlrl 7.6.2 / rdflib 7.6.0 (venv semweb-audit-scratch/newdefects/owl-rdf/venv): python -I .../owl-rdf/run_owlrl.py F.ttl ; python -I .../owl-rdf/query_owlrl.py F.ttl "ex:a rdf:type ex:B"
 Jena 5.2.0: DATA=$DATA sh .../owl-rdf/run_jena.sh F.ttl micro|mini|full "s p o"
 ROBOT 1.9.11 (HermiT 1.4.5.456, JFact 4.0.4): java -Xmx2g -jar robot.jar reason --reasoner hermit|jfact [--axiom-generators SubClass --exclude-tautologies structural] --input F.ofn --output $TMPDIR/o.ofn

### NOWLS-40
 ./run_pc2.sh "4.5.29 5.5.1" cases/NOWLS-40-rl-nonsimple.owx cases/NOWLS-40-rl-nonsimple.owl cases/NOWLS-40-el-schema-invalid.owx   (java/PC2.java, OWL API DL/EL/QL/RL profile checkers) -> outputs/NOWLS-40.owlapi.txt
 JDK validator (Validate.class from earlier audit) and lxml against owl2-xml-file.xsd -> outputs/NOWLS-40.schema.txt
 (.owl = ROBOT 1.9.11 'convert' of the .owx)

### NPROF-1
 ./run_pc2.sh "3.5.7 4.5.29 5.5.1" cases/NPROF-1-*.ofn > outputs/NPROF-1.owlapi.full.txt ; grep "^==\| RL inProfile" ... > outputs/NPROF-1.owlapi.txt
 grammar occurrence count: python3 on the text of full/owl-conformance/src/profiles.html -> outputs/NPROF-1.grammar-grep.txt

### NPROF-5
 ./run_pc2.sh "3.5.7 4.5.29 5.5.1" cases/NPROF-5-*.ofn ; Load.java via owl-syntax run.sh with functional-syntax parser (outputs/NPROF-5.owlapi-parse.txt)
 pyp.py (py-horned-owl 3.0.0 open_ontology_from_file ofn; funowl 0.2.3 to_python), venv semweb-audit-scratch/newdefects/owl-core/venv -> outputs/NPROF-5.python.txt

### OWLSTRUCT-2 (cases/OWLSTRUCT-2*.ofn)
 . semweb-audit-scratch/newdefects/owl-core/env.sh ; Run.java (earlier audit) in cls5 / cls4:
 java -Xmx2g -cp "$CP5" Run F.ofn $R5   (OWL API 5.1.9, HermiT 1.4.1.513, Openllet 2.6.5)  -> outputs/OWLSTRUCT-2.owlapi5-hermit-openllet.txt
 java -Xmx2g -cp "$CP4" Run F.ofn $R4   (ROBOT 1.9.11: OWL API 4.5.29, HermiT 1.4.1.432, JFact, ELK 0.6.0) -> outputs/OWLSTRUCT-2.owlapi4-hermit-jfact-elk.txt
 Konclude consistency -w 1 -i F.ofn (v0.7.0-1138) -> outputs/OWLSTRUCT-2.konclude.txt

### OWLSTRUCT-3 (cases/OWLSTRUCT-3-*.ofn): same commands as OWLSTRUCT-2 -> outputs/OWLSTRUCT-3.*.txt (ELK result consistent=true for both, not used)

### NOWL-26 (no implementation of plfn: functions found; function transcribed from 5.1.3 into XQuery/XPath)
 java -cp saxon/Saxon-HE-12.5.jar:saxon/xmlresolver-5.2.2.jar:saxon/xmlresolver-5.2.2-data.jar net.sf.saxon.Query -q:cases/NOWL-26-*.xq  (jars from Maven Central) -> outputs/NOWL-26.saxon.txt
 owl-syntax venv python -I ep.py (elementpath 5.1.4, XPath 3.1) -> outputs/NOWL-26.elementpath.txt

### NORDF-4
 sh .../owl-rdf/run_owlapi.sh 4|5 parse cases/NORDF-4-onproperties.ttl ; horned_probe.py (venv owl-rdf-based/wild/venv) ; owlready_classes.py (owl-rdf venv) ; query_owlrl.py ; run_jena.sh micro|full

### NORDF-5 (cases/NORDF-5-*.ttl): run_owlrl.py and run_jena.sh full as above -> outputs/NORDF-5.owlrl.txt, NORDF-5.jena.txt

### XOWL-4 (OWL API 3.5.7, 4.5.29, 5.5.1; jars in newdefects/owl-profiles/deps/<v>/lib)
 java -cp "deps/$v/lib/*:cls/$v" Two cases/XOWL-4-same-v1.ofn cases/XOWL-4-same-v2.ofn   (java/Two.java)  -> outputs/XOWL-4.owlapi.txt
 java -cp "deps/$v/lib/*:cls/$v" Imp cases/XOWL-4-dependent.ofn cases/XOWL-4-v2-published.ofn   (java/Imp.java, IRI mapper o -> v2 file) -> outputs/XOWL-4.owlapi-import.txt

### NVOC-12 (SWI-Prolog 10.0.1 via npm swipl-wasm 7.0.10 in semweb-audit-scratch/rif/wild/npm; no native swipl installed)
 node prov/run.mjs prov/tests.json  (prov/checker.pl = Cheney 2013 checker.pl from newdefects/vocab1/prov-run, prov_xml consult removed, local subset/2 added) -> outputs/NVOC-12.cheney-checker.txt

### NVOC-26, NVOC-30 (served time.ttl copy: cases/time-served.ttl)
 cat time-served.ttl data.ttl > merged.ttl ; owlrl closure (venv owl-rdf) ; robot.jar convert merged.ttl -> .ofn ;
 java -cp "$CP5:cls/ent5" Ent merged.ofn s p o   (java/Ent.java, RF="HermiT Openllet")  and  java -cp "$CP4:cls/ent4" Ent ... (RF="HermiT JFact")

### NVOCB-7 (cases/NVOCB-7-*; built by mk7.py from the served sosa-oboe.ttl and sosa.ttl, imports dropped; ROBOT convert to .ofn; Ent as for NVOC-26)

### NVOCB-9 (mk9.py builds the two variants from the served sosa-om.ttl + sosa.ttl; ROBOT convert; Ent as before, property assertion only used to obtain consistency)

### NVOCB-25, NVOCB-29 (mk25.py builds file/doc readings from served dcat.ttl; cases/NVOCB-29-merged.ttl = dcat.ttl + patterns; ROBOT convert; Run.java / Ent as before; Konclude on the minimal inputs)
 JFact crashes with an internal error on the full DCAT file (not used for NVOCB-29; for NVOCB-25 only the minimal inputs).
