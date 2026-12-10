# Commands (run 2026-12-10)

DATA=$DATA (local), W=$DATA/semweb-audit-scratch/newdefects/sparql-query,
C=cases/ (this directory), S=suite/ (copies of four W3C rdf-tests entries with their data).

- Apache Jena ARQ 6.3.0 (OpenJDK 21.0.11):
  `javac -proc:none -cp "$JENA/lib/*" RunJena.java; java -Xmx1g -cp ".:$JENA/lib/*" RunJena $C`
- Eclipse RDF4J 5.3.2 (MemoryStore; 6.x needs Java 25):
  `javac -cp "$RDF4J/lib/*" RunRdf4j.java; java -Xmx1g -cp ".:$RDF4J/lib/*" RunRdf4j $C | grep -E '^[a-z0-9_-]+\.r[qu]: '`
- rdflib 7.6.0 and pyoxigraph 0.5.14 (Python 3.12 venv):
  `python -I run_py.py rdflib $C`, `python -I run_py.py oxigraph $C`
- Comunica @comunica/query-sparql-rdfjs-lite 5.5.1 with n3 2.13.12 (Node 22.24.0):
  `node run.mjs $C`

Each runner loads <name>.ttl (if present) into an empty in-memory store with base
http://example.org/base/, runs <name>.rq (query) or <name>.ru (update), and prints one line.
Rows are sorted unless the query has ORDER BY. Blank nodes print as _:bnode; UNBOUND = no value.
Outputs: outputs/out_<tool>.txt (cases) and outputs/out_suite.txt (suite, all tools).
