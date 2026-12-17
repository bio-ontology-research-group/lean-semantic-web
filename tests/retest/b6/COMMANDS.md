# Commands (batch b6). All tools reused from $DATA/semweb-audit-scratch (rdf-model/wild: rdflib 7.2.1,
# pyoxigraph 0.5.14, N3.js 2.13.12, RDF4J Rio 5.1.4, Jena riot 6.3.0 and 5.2.0, rapper 2.0.16, PyLD 3.3.0,
# rdf-canonize 5.0.0, Ruby rdf-normalize 0.7.0, Titanium RDFC 4.1.1). WK=.../retest/b6, TMPDIR=$WK/tmp.
# Parser matrix: scripts/parse_all.sh nt|nq|ttl|trig FILES   (scripts/p_*.py, p_n3.mjs, Rio5.java compiled into work/)

bash scripts/parse_all.sh nq cases/XRDF-15.nq > outputs/XRDF-15.parsers.txt
python3 -I scripts/extract_ex.py <saved spec html> N   # prints Example N as printed (tags removed); used for NSYN-2, NSYN-8, NSYN-10
# printed examples saved to cases/*.printed.*; repaired versions to cases/*.fixed.*
bash scripts/parse_all.sh trig cases/NSYN-2.printed.trig cases/NSYN-2.fixed.trig > outputs/NSYN-2.parsers.txt
bash scripts/parse_all.sh ttl cases/NSYN-8.printed.ttl cases/NSYN-8.fixed.ttl > outputs/NSYN-8.parsers.txt
bash scripts/parse_all.sh ttl cases/NSYN-10.ex24.printed.ttl cases/NSYN-10.ex26.printed.ttl cases/NSYN-10.ex24.fixed.ttl cases/NSYN-10.ex26.fixed.ttl > outputs/NSYN-10.parsers.txt
bash scripts/parse_all.sh ttl cases/NSYN-10.ex25.source.ttl cases/NSYN-10.ex23.source.ttl > outputs/NSYN-10.sources.parsers.txt
bash scripts/parse_all.sh ttl cases/XRDF-16.ttl > outputs/XRDF-16.parsers.txt
setsid python3 -I scripts/ctserver.py cases/XRDF-17 &   # local test server on a free port (127.0.0.1 only), then: bash scripts/http_all.sh PORT > outputs/XRDF-17.http.txt
# XRDF-24 canonicalisers (RDFC-1.0; PyLD does URDNA2015), one file per input and tool in outputs/XRDF-24/
python3 gen: cases/XRDF-24/raw_*.nq (one raw control character each) and escaped_all.nq
$W/venv/bin/python -I scripts/canon_pyoxi.py outputs/XRDF-24 FILES; $W/venv/bin/python -I scripts/canon_pyld.py outputs/XRDF-24 FILES
node scripts/canon_js.mjs outputs/XRDF-24 FILES        # rdf-canonize 5.0.0 (scripts/node_modules symlinked to the earlier install)
GEM_HOME=$W/gems GEM_PATH=$W/gems ruby scripts/canon_rb.rb outputs/XRDF-24 FILES   # rdf-normalize 0.7.0
java -Xmx1g -cp "work:$W/java/*" CanonTit outputs/XRDF-24 FILES   # Titanium RDFC 4.1.1
# JSON-LD cases (cases/<id>/case.json + inputs); runner copied from the earlier audit (scripts/jsonld/*, installs under $S/newdefects/jsonld:
# jsonld.js 9.0.0, PyLD 3.3.0, rdflib 7.6.0 JSON-LD plugin, Ruby json-ld 3.3.2, Titanium JSON-LD 1.7.0; Titanium 2.0.0 and Rust json-ld 0.23.0 for expand)
DATA=$S bash scripts/jsonld/runall.sh cases/NJLD-9a cases/NJLD-9b   # writes cases/<n>/out/<tool>.txt; copied to outputs/<n>.<tool>.txt
DATA=$S bash scripts/jsonld/runall.sh cases/NJLD-32a cases/NJLD-32b cases/NJLD-33 cases/NJLD-33b cases/NJLD-37a cases/NJLD-37b
DATA=$S bash scripts/jsonld/runall.sh cases/NJLD-22 cases/NJLD-22-control   # plus Titanium 2.0.0 (RunTitanium2) and Rust json-ld 0.23.0 (rust-runner) on the same dirs
DATA=$S bash scripts/jsonld/runall.sh cases/NJLD-23a cases/NJLD-23b cases/NJLD-23c  # plus Titanium 2.0.0 and Rust json-ld 0.23.0 as for NJLD-22
bash scripts/parse_all.sh ttl cases/NSYN-4/labels.ttl > outputs/NSYN-4.parsers.txt
DATA=$S bash scripts/jsonld/runall.sh cases/NJLDF-33 cases/NJLDF-34a cases/NJLDF-34b cases/NJLDF-34c  # plus Titanium 2.0.0 and Rust json-ld 0.23.0
DATA=$S bash scripts/jsonld/runall.sh cases/NJLDF-34d  # plus Titanium 2.0.0 and Rust json-ld 0.23.0
# XRDF-2, XRDF-10, NRDF-17 (RDFS reasoners, runners copied from the earlier audit): 
JL=$W/jena/ex/apache-jena-6.3.0/lib (also 5.2.0); javac -d work/j63 -cp "$JL/*" scripts/JenaRdfs.java
java -cp "work/j63:$JL/*" JenaRdfs cases/XRDF-2/S.ttl cases/XRDF-2/E-ask.rq > outputs/XRDF-2.jena630.txt
$S/rdf-semantics/wild/venv/bin/python -I scripts/run_py.py cases/XRDF-2/S.ttl cases/XRDF-2/E-ask.rq > outputs/XRDF-2.owlrl.txt   # rdflib 7.6.0 + owlrl 7.6.2
(XRDF-10: same with cases/XRDF-10/*, Jena 5.2.0 and 6.3.0; NRDF-17: cases/NRDF-17/* with Jena 6.3.0)
$S/rdf-semantics/wild/venv/bin/python -I scripts/owlrl_show.py cases/XRDF-2/S.ttl > outputs/XRDF-2.owlrl-closure.txt
# The JSON file for the web page is produced from the saved outputs by: python3 -I scripts/build_json.py   (writes tests/b6.json; every "output" is a verbatim line from outputs/)
