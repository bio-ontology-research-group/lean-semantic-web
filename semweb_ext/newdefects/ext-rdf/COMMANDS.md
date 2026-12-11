# Commands (report audit/semweb/newdefects/ext-rdf.md, ids XRDF-n), run 2026-12-11

DATA=$DATA/semweb-audit-scratch (the scratch root). Tools reused, nothing installed:
W=$DATA/rdf-model/wild (rdflib 7.2.1 + pyoxigraph 0.5.14 + PyLD 3.3.0 venv, N3.js 2.13.12 and
rdf-canonize 5.0.0 under js/node_modules, RDF4J Rio 5.1.4, Jena riot 6.3.0 and 5.2.0, Ruby
rdf-normalize 0.7.0 gems, Titanium RDFC 4.1.1 jars), $DATA/rdf-semantics/wild/venv (rdflib 7.6.0,
owlrl 7.6.2), system rapper 2.0.16, OpenJDK 21.0.11. Scratch: $DATA/newdefects/ext-rdf/work.

Parser matrix (scripts copied from semweb_ext/newdefects/rdf-syntax/scripts, scratch dir changed):

    javac -d $DATA/newdefects/ext-rdf/work -cp "$W/rdf4j/lib/*" scripts/Rio4.java
    bash scripts/run_all_parsers.sh nt inputs/ttl11_bom.nt inputs/nt2_nonascii_bnode.nt \
         inputs/nt3_lower_hex.nt inputs/c12_prefixed_as_iri.nt inputs/r14_dirlang_no_tag.nt  > out/nt_readers.txt
    bash scripts/run_all_parsers.sh ttl inputs/ttl11_bom.ttl inputs/r14_dirlang_no_tag.ttl  > out/ttl_nq_readers.txt
    bash scripts/run_all_parsers.sh nq  inputs/ttl11_bom.nq                                 >> out/ttl_nq_readers.txt

Canonicalisers (RDFC-1.0 unless noted; one output file per tool in out/canon/):

    $W/venv/bin/python -I scripts/canon_pyoxi.py out/canon FILES      # pyoxigraph 0.5.14
    $W/venv/bin/python -I scripts/canon_pyld.py  out/canon FILES      # PyLD 3.3.0, URDNA2015
    (cd $W/js && node <copy of scripts/canon_js.mjs> out/canon FILES)  # rdf-canonize 5.0.0
    GEM_HOME=$W/gems GEM_PATH=$W/gems ruby scripts/canon_rb.rb out/canon FILES   # rdf-normalize 0.7.0
    java -Xmx1g -cp "work:$W/java/*" CanonTit out/canon FILES           # Titanium RDFC 4.1.1
    FILES = inputs/c10_*.nq inputs/c12_control_chars.nq inputs/c12_control_raw.nq

URGNA2012 graph-name test (XRDF-21):

    $W/venv/bin/python -I scripts/urgna_pyld.py inputs/c11_urgna_graphname.nq  > out/c11_urgna.txt
    GEM_HOME=$W/gems GEM_PATH=$W/gems ruby scripts/urgna_rb.rb inputs/c11_urgna_graphname.nq >> out/c11_urgna.txt

RDFS reasoners (runners copied from semweb_ext/newdefects/rdf-core):

    JL=$W/jena/ex/apache-jena-6.3.0/lib; PY=$DATA/rdf-semantics/wild/venv/bin/python
    javac -d work/jena63 -cp "$JL/*" scripts/JenaRdfs.java
    java -Xmx1g -cp "work/jena63:$JL/*" JenaRdfs inputs/r15_reifies.ttl inputs/r15_ask.rq > out/r15_jena630.txt
    $PY -I scripts/run_py.py inputs/r15_reifies.ttl inputs/r15_ask.rq                    > out/r15_py.txt
    (same two commands with inputs/o17_empty.ttl inputs/o17_ask.rq -> out/o17_jena630.txt, out/o17_py.txt)

GitHub texts were read with `gh api` (read-only); fetched W3C pages were saved under
$DATA/newdefects/ext-rdf/dl/ (not in the repository).
