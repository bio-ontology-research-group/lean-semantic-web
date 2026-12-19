# Batch c6 commands (work dir = this directory; TMPDIR=$W/tmp; run from $W)

Tools. Reused read-only from earlier rounds: Python venv `newdefects/ext-vocab/venv` (rdflib 7.6.0, owlrl, prov 3.3.1) = `$PY`;
Apache Jena ARQ 3.13.1 (`newdefects/owl-core/jena/apache-jena-3.13.1/bin/arq`, riot); pySHACL 0.40.2, Jena SHACL 6.3.0, TopBraid SHACL 1.5.0
(`shacl/wild/...`, wrapper `tools/shacl3.sh` = copy of retest/b5 wrapper writing into `outputs/`); JDK 21; Maven 3.9.9 (retest/b17/tools).
Installed new under `tools/`: `tools/odrl` (npm odrl-evaluator 0.6.0), `tools/st` (npm schema-dts 2.1.0, typescript 7.1.2),
`tools/pv` (Maven: org.openprovenance.prov:prov-validation 2.5.0 + prov-interop 2.5.0, libs in `tools/pv/lib`).

- NVX-2, 3, 4: untestable (no PROV-SEM implementation; see report).
- NVX-5: `java -cp "java:tools/pv/lib/*" Pv cases/nvx5_ok.provn cases/nvx5_source_activity.provn cases/nvx5_source_entity_and_activity.provn` -> outputs/NVX-5.provtoolbox-validation.txt (driver java/Pv.java, compiled with `javac -proc:none -cp "tools/pv/lib/*" -d java java/Pv.java`)
- NVX-6: `java -Xmx2g -cp "java:tools/pv/lib/*" Pv cases/nvx6_two_ends.provn cases/nvx6_two_starts.provn cases/nvx6_two_ends_with_activity_stmt.provn cases/nvx6_two_ends_same_time.provn` -> outputs/NVX-6.provtoolbox-validation.txt
- NVX-3 exploratory (not counted): `... Pv cases/nvx3_same_id.provn cases/nvx3_distinct_ids.provn` -> outputs/NVX-3.provtoolbox-validation.txt
- NVX-18/19/20: `node run_odrl.js policy.ttl request.ttl sotw.ttl` (MULTI=1 selects ODRLEngineMultipleSteps): cases/nvx19*_policy.ttl, nvx19*_request.ttl, nvx19_sotw.ttl -> outputs/NVX-19.*.txt; greps -> outputs/NVX-18.odrl-evaluator.txt, outputs/NVX-20.odrl-evaluator.txt
- SCHEMA-ORG-O3..O8: `cd cases/ts && ../../tools/st/node_modules/.bin/tsc -p tsconfig.json` (o3..o8.ts) -> outputs/SCHEMA-ORG-O*.schema-dts.txt
- SCHEMA-ORG-O5/O6/O7 XSD probes: `$PY -I cases/xsd_probe.py` -> outputs/SCHEMA-ORG-O5-O6-O7.rdflib-xsd.txt ;
  `JVM_ARGS="-Xmx2g -Djava.io.tmpdir=$W/tmp" arq --data cases/empty.ttl --query cases/xsd_probe.rq` -> outputs/SCHEMA-ORG-O5-O6-O7.jena-arq-xsd.txt
- SCHEMA-ORG-O3/O4/O8/O11 vocabulary queries on full/schema-org/src/schemaorg-current-https.ttl: `$PY -I cases/run_q.py <ttl> cases/q_o11.rq cases/q_o4.rq cases/q_o4b.rq cases/q_o3.rq cases/q_o8.rq` and the same queries with `arq --data <ttl> --query ...` -> outputs/SCHEMA-ORG-vocab-queries.{rdflib,jena-arq}.txt
- SCHEMA-ORG-O4 JSON-LD: rdflib `Graph.parse(cases/o4_bool.jsonld, format="json-ld")` and `riot --output=ntriples cases/o4_bool.jsonld` -> outputs/SCHEMA-ORG-O4.{rdflib-jsonld,jena-riot-jsonld}.txt
- SCHEMA-ORG-O11: page headings grep of saved term pages -> outputs/SCHEMA-ORG-O11.page-headings.txt
- DC-TERMS-O8: `$PY -I cases/run_foaf.py foaf-index.rdf foaf-spec.html` and arq on cases/q_foaf*.rq -> outputs/DC-TERMS-O8.{rdflib,jena-arq}.txt
- DCAT-AP-O1: `tools/shacl3.sh DCAT-AP-O1.<case> cases/dcat-ap-SHACL.ttl cases/dcatap_o1_<case>.ttl` -> outputs/DCAT-AP-O1.*.{pyshacl,jena,topbraid}.txt
- DCAT-AP-O2: `tools/shacl3.sh DCAT-AP-O2.example11{a,b} cases/dcat-ap-SHACL.ttl cases/dcatap_o2_example11{a,b}_*.ttl`
- JSON out: `python3 build_out.py` (copies lines from outputs/ verbatim).
