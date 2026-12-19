# COMMANDS (batch c19). HOME=$W/home TMPDIR=$W/tmp, W=.
Tools: RMLMapper 8.1.0-r380 (rml.jar -> newdefects/rdb/tools), morph-kgc 2.11.0 (venv $W/v, pip), rdflib 7.6.0 (same venv), JDK 21.
run.sh <case> [rml|mkgc]: java -Xmx2g -jar rml.jar -m cases/<case>.rml.ttl -s nquads ; python -m morph_kgc <ini with mappings=cases/<case>.rml.ttl, N-TRIPLES, 1 process>
