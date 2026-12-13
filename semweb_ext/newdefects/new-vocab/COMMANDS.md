# Commands for group new-vocab (ids NVX-n)

`DATA` = scratch root of the audit (installed tools); `PY` = Python venv of an earlier round
(`$DATA/newdefects/ext-vocab/venv/bin/python`: rdflib 7.6.0, owlrl 7.6.2, prov 3.3.1);
Jena ARQ 3.13.1 = `$DATA/newdefects/owl-core/jena/apache-jena-3.13.1/bin/arq`;
OWL API 4.5.29 + HermiT 1.4.5.456 + JFact 4.0.4 + ELK 0.6.0 come from ROBOT 1.9.11
(`$DATA/vocabularies/wild/jars/robot.jar`); JDK 21.0.11. Run all commands from `cases/`.
All inputs saved from the official locations on 2026-12-12 carry the date in the file name.

- NVX-1: `$PY -I run_nvx1_provpy.py nvx1_primary_hyphen.provn nvx1_primary_nohyphen.provn` -> outputs/NVX-1.prov-py.txt
- NVX-7: as-printed queries: `rdflib` (`Graph.query` on ex1.ttl) and `arq --data ex1.ttl --query q_*.rq` -> outputs/NVX-7.*-as-printed.txt;
  punctuation-repaired query: `bash run_nvx1.sh` -> outputs/NVX-7.rdflib.txt and NVX-7.arq.txt
- NVX-8: `$PY -I run_void.py` -> outputs/NVX-8.rdflib.txt
- NVX-9: `bash run_owlapi_tool.sh --reasoner hermit dqv-spec-file.ttl nvx_dqv_metrics.ttl` (OpenLlet fails with a NoSuchMethodError, recorded) and `$PY -I run_dqv_owlrl.py`
- NVX-10: `bash run_owlapi_tool.sh --reasoner {hermit,jfact,elk} --types vcard-spec-file.ttl nvx_vcard_members.ttl`
- NVX-11, NVX-12: `$PY -I run_dct_dangling.py dct-terms-saved.ttl dct-terms-live-20261212.ttl`
- NVX-13..17: `bash run_ent.sh <hermit|jfact> <ontology files> <data.ttl> -- "<check>" ...` (`java/Ent.java`, compiled with
  `javac -cp robot.jar`); checks `op`, `type`, `sat`, `consistent`, `types`; the data files declare the properties because the
  OWL API reads each document on its own.
- NVX-15 additionally: `bash run_owlapi_tool.sh --prof --reasoner hermit nvx_lime_literal.ttl`
- NVX-2..6, 12 (text part), 16, 18..20: no execution possible or meaningful, see the report.
