# Batch b13, run 2026-12-16. WORK = this directory ($DATA/semweb-audit-scratch/retest/b13), TMPDIR=$WORK/tmp.
All Java runs with JAVA_TOOL_OPTIONS=-Xmx2g, OpenJDK 21.0.11. Maven 3.9.9 from $DATA/semweb-audit-scratch/newdefects/owl-profiles/apache-maven-3.9.9.

## SSSOM-O6, SSSOM-O8 (SSSOM-Java 1.13.2 from Maven Central, org.incenp:sssom-cli/sssom-core/sssom-ext; jars copied to lib/ with mvnp/pom.xml: mvn dependency:copy-dependencies)
javac -cp "lib/*" -d cls src/SH.java src/VH.java
java -cp "cls:lib/*" SH                                    -> outputs/SSSOM-O6.sssom-java.txt  (builds mappings with similarity_score ties via the API, prints hash and TSV writer output)
java -cp "cls:lib/*" VH cases/vecN.sssom.tsv  (N=1..5, the five test vectors of the hashing page) -> outputs/SSSOM-O8.sssom-java.vectors.txt
java -cp "cls:lib/*" VH cases/SSSOM-O8.sort_unit.sssom.tsv, cases/t_*.tsv  -> outputs/SSSOM-O8.sssom-java.*.txt
python3 -I cases/fnv_sexp.py ; python3 -I cases/fnv_signed.py     (my own transcription of the hashing text, used only as reference)
sssom-py 0.4.23 (venv .../newdefects/new-obo/venv): no hashing function; `sssom` command did not return within 2 minutes in this environment (hung at startup), so not used.

## SHACL-AF-O7 (functions: parameter order). Inputs cases/SHACL-AF-O7/t*-shapes.ttl + data.ttl. Engines: TopBraid SHACL 1.5.0 (TB2 runner), Corese 4.6.2, pySHACL 0.40.2 with -a. (Jena 6.3.0 and pySHACL without -a ignore sh:SPARQLFunction.)
./run_fn.sh t1_tie_order|t2_case|t3_numeric|t4_partial|t5_same_local   -> outputs/SHACL-AF-O7.<case>.all.txt (filtered lines) ; run_fn_raw.sh for t1, t4 -> *.raw.txt (unfiltered)
## SHACL-AF-O9 (node expression types)
javac -cp "$W/jars/tb/lib/*" -d cls src/TBExpr.java src/TBRule.java ; java -cp "cls:$W/jars/tb/lib/*" TBExpr cases/SHACL-AF-O9/ambiguous.ttl ; java ... TBRule cases/SHACL-AF-O9/rule.ttl|rule_r1only.ttl
$W/py/v/bin/python -I src/psrule.py cases/SHACL-AF-O9/rule_r1only.ttl|rule.ttl     (pySHACL 0.40.2 advanced=True, rdflib 7.6.0)
   W=$DATA/semweb-audit-scratch/shacl/wild
## SPARQL-RL-O13 (LD Patch slice order). Ruby gems into gems/ (GEM_HOME): ld-patch 3.3.1, rdf 3.3.4, rdf-turtle 3.3.1, sparql 3.3.2
ruby src/ldp.rb cases/SPARQL-RL-O13/data.ttl|data_short.ttl cases/SPARQL-RL-O13/p*.ldpatch
Python ld-patch-py (pchampin, 0.9, github tarball): Python 2 source (ur"" literals, unichr), not runnable here; banana-ldpatch (Scala) not tried.
## SPARQL12-O15 (results XML version): inputs cases/SPARQL12-O15/c*.srx
java -cp "cls:$JENA/lib/*" JenaRes ... (Jena 6.3.0 ResultSetMgr.read RS_XML); java -cp "cls:$RDF4J_5.3.2/lib/*" R4Res ...; src/ox_res.py (pyoxigraph 0.5.14); src/rdflib_res.py (rdflib 7.2.1); node/run.mjs (npm sparqlxml-parse 3.3.0, in node/)
## SPARQL12-O18 (entailment): Jena 6.3.0 RDFS InfModel (src/JenaEnt.java); RDF4J 6.1.0 SchemaCachingRDFSInferencer (src/R4Ent.java; RDF4J 6.x needs Java 25: Temurin 25.0.5.1 unpacked in jdk25/, jars from mvn6/pom.xml into lib6/). RDF4J 5.3.2 cannot parse triple term syntax.
## SPARQL12-O9 (VERSION "1.2-basic"): cases/SPARQL12-O9/*.rq ; Jena RunJena, pyoxigraph src/ox_q.py (0.5.14), Comunica 5.5.1 run.mjs (existing runners of newdefects/sparql-query), RDF4J 6.1.0 src/R4Q.java
## HDT-O12: hdt-java 3.0.10 (from newdefects/new-rdf/hdtjava). rdf2hdt.sh -> hdt/ex1.hdt ; java -cp cls_hdt:lib/* HdtCraft hdt/ex1.hdt cases/HDT-O12 (rewrites the triples control information with other option strings and a recomputed CRC16) ; HdtRead cases/HDT-O12/v*.hdt
java -cp cls:lib/* VH cases/SSSOM-O6.ties.sssom.tsv (file has similarity_score -0.0625: reader rejects)

## SSSOM-O8, repeated 2026-12-21 after the maintainer's answer (mapping-commons/sssom#601): extension slots switched on
javac -cp "lib/*" -d cls2 src/VH2.java ; java -cp "cls2:lib/*" VH2 cases/vecN.sssom.tsv (N=1..5) -> outputs/SSSOM-O8.sssom-java.vectors.extensions-on.txt
VH2 sets TSVReader.setExtraMetadataPolicy to NONE (the default, used in the first run), DEFINED and UNDEFINED. Result: default (NONE) reproduces vectors 1 to 3; DEFINED 1 to 4; UNDEFINED 1, 3, 4 and 5. Vectors 4 and 5 are reproduced once extensions are on, so the first run's result came from the default. Vector 2 differs under UNDEFINED because its file uses record_id (a 1.1 slot) without sssom_version, so the slot is read as an undeclared extension (see SSSOM-O16).
