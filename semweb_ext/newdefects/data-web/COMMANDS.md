# Commands (run 2026-12-11)

DATA=$DATA (local), W=$DATA/semweb-audit-scratch/newdefects/data-web (installs),
E=this directory. Raw outputs are in `out/` (SPARQL engines) and `csvw/<case>/out_*.txt` (CSVW tools).

## Data Cube (directories `cube/`, `cube2/`, `cube-norm/`)

Each case is `<name>.ttl` (data) plus `<name>.rq` (the integrity-constraint query copied verbatim
from the Recommendation, section 11.1; `ic17_rewritten_missing.rq` replaces `HAVING (?count != ?numMeasures)`
by `HAVING (COUNT(?obs2) != ?numMeasures)`). Runners are copies of the sparql-query group's runners (`runners/`).

- Apache Jena ARQ 6.3.0 (OpenJDK 21.0.11): `javac -proc:none -cp "$JENA/lib/*" RunJena.java; java -Xmx1g -cp ".:$JENA/lib/*" RunJena $E/cube > out/cube_jena.txt`
- Eclipse RDF4J 5.3.2 (MemoryStore): `java -Xmx1g -cp ".:$RDF4J/lib/*" RunRdf4j $E/cube | grep -E '^[A-Za-z0-9_-]+\.r[qu]: ' > out/cube_rdf4j.txt`
- rdflib 7.6.0, pyoxigraph 0.5.14 (Python 3.12): `python -I runners/run_py.py rdflib $E/cube`, `... oxigraph $E/cube`
- Same four commands on `cube2/` give `out/cube2_*.txt`.
- Phase 1 against full RDFS (`cube-norm/`): `$JENA/bin/update --data=untyped_dsd.ttl --update=phase1.ru --dump > phase1_out.ttl; $JENA/bin/sparql --data=phase1_out.ttl --query=ic3.rq`;
  `$JENA/bin/infer --rdfs=vocab-cube.ttl untyped_dsd.ttl > rdfs_out.nt; $JENA/bin/sparql --data=rdfs_out.nt --query=ic3.rq` (out/cube_norm_jena.txt);
  rdflib 7.6.0 + owlrl 7.6.2: `python -I cube-norm/norm_py.py cube-norm` (out/cube_norm_py.txt).
  `phase1.ru` is Phase 1 of section 10.1 verbatim; `vocab-cube.ttl` is http://purl.org/linked-data/cube (version 0.2).
- Disjointness in the vocabulary file: `python -I cube-norm/disj_py.py cube-norm` (owlrl 7.6.2 OWLRL_Semantics; out/cube_disjoint_owlrl.txt).
- Comunica could not be run: the installed Comunica 5 needs Node 22, the machine has Node 20.19.2.

## CSVW (directory `csvw/`)

`DATA=... csvw/run_csvw.sh csvw/<case>` runs, for every `*.csv` in the case directory (with its
`*-metadata.json` when present):
- rdf-tabular 3.3.0 (Ruby 3.3.8, gem `rdf` 3.3.4): `rdf serialize --input-format tabular --output-format ntriples --minimal --validate`, `rdf tabular-json --input-format tabular --minimal`, `rdf validate --input-format tabular`
- Swirrl csv2rdf 0.7.1 (Linux native build from the GitHub release): `csv2rdf -t <csv> [-u <metadata>] -m minimal`
- csvw (Python package) 4.2.0: `python -I csvw/csvw_py.py <input>` (`CSVW(url, validate=True).to_json()`; the `csvw2json` command crashes on local metadata files with "PosixPath is not JSON serializable") and `csvwvalidate -v`.
Output: `csvw/<case>/out_<name>.txt`, local paths replaced by `$CASE` and `$W`.

Cases: p1 (Model Example 20), p2 (`""` cell), p2b (cell starting with `"""`), p3 (quoted last field),
p4 (empty header cells), p6 (header false), p8 (header only), m2 (row starting with `#`), m3 (cells with
surrounding spaces, no metadata), m4 (datatype NCName), c3/c3b (Model Example 12 configuration),
c4 (Model Example 13 configuration), j2 (INF, NaN, -INF as double).

## LDP

`ldp/ldp-live-2026-12-11.ttl`: `curl -sL -H "Accept: text/turtle" https://www.w3.org/ns/ldp` (identical to the
translator's saved copy). No LDP server was run (see the report, "Not done").
