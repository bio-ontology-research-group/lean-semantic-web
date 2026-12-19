# Commands, batch c10 (VOID-DQV-*)
Environment: HOME=work/home, TMPDIR=work/tmp, `JAVA_TOOL_OPTIONS=-Djava.io.tmpdir=work/tmp`. S = DATA/full/void-dqv/src (saved spec pages + vocabulary files). DATA = <work>
Tools (reused read-only): rdflib 7.6.0 + owlrl 7.6.2 (DATA/newdefects/ext-vocab/venv), Apache Jena 3.13.1 riot/arq/infer/rdfcompare (DATA/newdefects/owl-core/jena), Raptor rapper 2.0.16 (system),
OWL API 4.5.29 + HermiT 1.4.5.456 + JFact 4.0.4 + ELK 0.6.0 from ROBOT 1.9.11 (DATA/vocabularies/wild/jars/robot.jar), Java drivers `Ent` (cases from earlier round, copied to java/) and `Tool` (DATA/newdefects/vocab2/java),
jsonld.js 9.0.0 (DATA/retest/c1/npm/node_modules), Node 20.19.2.
Examples were cut out of the saved HTML with `ex.py`/`split.py` (tmp/ex/<doc><n>.txt); prefix headers from `hdr.py`/`mk.py`; `fixnl.py` joins line breaks inside short literals, `fix610.py` adds one missing semicolon (only where noted).
- O14: `mk.py tmp/ex/dqvNN.txt cases/o14/dqvNN.{s2,full}.ttl {s2|full}`; `parse3.sh <file> turtle` (rdflib, riot --validate, rapper -c) -> outputs/VOID-DQV-O14.all-tools.txt
- O15: same for dqv03..39 (full prefix header; dqv06 as trig) -> outputs/VOID-DQV-O15.all-tools.txt
- O16: cases/o16 (dqv69.fixed.ttl; q1..q3.rq; xsdcheck.py): rdflib and `arq --data ... --query ...` -> outputs/VOID-DQV-O16.*
- O17: `run_ent.sh {hermit|jfact} cases/o17/*.ttl -- consistent ...`; `robot convert -f ofn`; owlrl_check.py -> outputs/VOID-DQV-O17.*
- O20: `run_ent.sh {hermit|jfact|elk} cases/o20/inv_sub.ttl -- "op ..."` (ELK left out, see outputs/VOID-DQV-O20.elk-not-used.txt)
- O21, O22: cases/o21, cases/o22 SPARQL (rdflib, arq) -> outputs/VOID-DQV-O21.*, O22.*
- O24: cases/o24 (rdflib graph check, arq query) -> outputs/VOID-DQV-O24.*
- O26, O27: cases/o26 (parse3.sh on the three examples; q.rq, ask_usage.rq with rdflib and arq)
- O28: cases/o28 chk.py (owlrl) and `infer --rdfs=vcard.ttl data.ttl` (Jena)
- O29: cases/o29 `run_tool.sh --prof vcard_{file,noorg}.ttl` (OWL API), chk.py (owlrl), Jena infer
- O30: cases/o30 run_rdflib.py; riot on corky.*; `node run_jsonldjs.mjs` (local loader for the saved context)
- O32: cases/o32 `run_ent.sh {hermit|jfact} vcard.ttl corky.ttl -- "type ..."`; owlrl; Jena infer
- X1, X2: cases/x1, cases/x2 (rdflib, arq, HermiT)
- build.py writes the result JSON from the saved outputs.
