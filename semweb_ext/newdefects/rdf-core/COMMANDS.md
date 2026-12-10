# Commands (rdf-core group)

$DATA = $DATA (scratch tools live under $DATA/semweb-audit-scratch).

    JL=$DATA/semweb-audit-scratch/rdf-semantics/wild/jena/apache-jena-5.2.0/lib     # Apache Jena 5.2.0
    RL=$DATA/semweb-audit-scratch/rdf-semantics/wild/r4j/lib                        # Eclipse RDF4J 5.1.3
    PY=$DATA/semweb-audit-scratch/rdf-semantics/wild/venv/bin/python                # rdflib 7.6.0, owlrl 7.6.2, pyoxigraph 0.5.14
    javac -d jena -cp "$JL/*" JenaRdfs.java ; javac -d r4j -cp "$RL/*" Rdf4jRdfs.java   (OpenJDK 21.0.11)

    # NRDF-1 (rdfs-valid table)
    java -Xmx2g -cp "jena:$JL/*" JenaRdfs  t1-rdfs-valid.ttl t1-check.rq   > out-t1-jena.txt
    java -Xmx2g -cp "r4j:$RL/*"  Rdf4jRdfs t1-rdfs-valid.ttl t1-check.rq   > out-t1-rdf4j.txt
    $PY -I run_py.py                       t1-rdfs-valid.ttl t1-check.rq   > out-t1-py.txt

    # NRDF-2 (Appendix D.1 reification example), both queries, all tools
    for q in t2-ask.rq t2-ask-shared.rq; do  (same three commands with t2-reif-premise.ttl $q) ; done > out-t2.txt
