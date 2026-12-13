# Commands (run 12 Dec 2026; group new-query-shapes, ids NQSX-n)

DATA=<data> (local data disk, written $DATA in saved logs). Inputs under cases/NQSX-n/, raw outputs under outputs/NQSX-n.<tool>.txt.
Scratch/installs: $DATA/semweb-audit-scratch/newdefects/new-query-shapes/ (fetched current specs in cur/, GitHub issue and PR lists in gh/, pySHACL+js venv in vjs/, shaclc-parse in npm/).
Reused (read-only) tools from earlier rounds: Jena 6.3.0 ($DATA/semweb-audit-scratch/sparql-query/wild/jena/apache-jena-6.3.0), RDF4J 5.3.2, rdflib 7.6.0, pyoxigraph 0.5.14,
Comunica query-sparql-rdfjs-lite 5.5.1 (Node 22.24.0), pySHACL 0.40.2, TopBraid SHACL 1.5.0 (TB2 runner), Corese 4.6.2, shex.js @shexjs/cli 1.0.0-alpha.33, rudof 0.3.45,
Saxon-HE 12.5, elementpath 5.1.4 (venv deleted after use; `pip install elementpath` into a fresh venv gives the same).
Newly installed: pyshacl[js] 0.40.2 with pyduktape2 0.5.0 (venv vjs), npm shaclc-parse 2.0.0 + n3 (npm/).

SPARQL cases (NQSX-1, 2, 3, 7, 21): `./run_sparql.sh NQSX-n` (wraps the earlier runners RunJena, RunRdf4j, run_py.py, run.mjs of semweb_ext/newdefects/sparql-query/runners; engines Jena, RDF4J, rdflib, Oxigraph, Comunica).
NQSX-6 (TSV): Jena `java -cp "$JENA/lib/*" arq.sparql --data tsv.ttl --query tsv.rq --results TSV`; RDF4J runners/TsvRdf4j.java (SPARQLResultsTSVWriter); Oxigraph runners/tsv_py.py oxigraph; rdflib has no TSV serializer (runners/tsv_py.py rdflib fails, saved as one line).
NQSX-10: `DATA=... MAXL=14 bash ../shacl/run_all.sh cases/NQSX-10/<name>-shapes.ttl cases/NQSX-10/sibling-data.ttl` for the four sibling-* shapes (pySHACL, Jena, TopBraid, Corese) -> outputs/NQSX-10.all.txt.
NQSX-12: run_all.sh on cases/NQSX-12 (default engines, pySHACL without -a ignores sh:expression) and `pyshacl -a -s shapes.ttl -df turtle -sf turtle -f turtle data.ttl`.
NQSX-13: in cases/NQSX-13: `vjs/bin/pyshacl --js -s shapes.ttl -df turtle -sf turtle -f turtle data.ttl`.
NQSX-14, 15, 16: `./run_shapemap.sh NQSX-n [shapemap-file] [output-tag]` (shex.js `shex-validate -x schema.shex -d data.ttl -m <shapemap> --human`; `rudof shex-validate -s schema.shex -m shapemap.txt --shapemap-format compact data.ttl`).
NQSX-17: `shacl parse --output=RDF file.shaclc` (Jena) and `node run.mjs file.shaclc` (shaclc-parse, runners/shaclc.mjs); validation with pySHACL 0.40.2 `-f human`. ebg-shapes.shaclc is a copy of model/ebg-shapes.shaclc at euBusinessGraph/eubg-data (commit 8fdcf949, 9 Aug 2021), fetched with `gh api` raw content.
NQSX-18..21 (XPath): runners/xp_saxon.sh cases/NQSX-n/exprs.txt (Saxon-HE 12.5 net.sf.saxon.Query), runners/xp_elementpath.py cases/NQSX-n/exprs.txt (elementpath XPath31Parser); NQSX-21 also float_cast*.rq via run_sparql.sh and cases/NQSX-21/trunc_calc.py.
Not run (reason in the report): NQSX-4, 5, 8, 11 (no implementation), NQSX-7 as SPARQL-RL (only the CONSTRUCT analogue ran), NQSX-9 (ldpatch 0.9 pins rdflib 4.2.0 and does not import on Python 3.12: `ImportError: cannot import name 'pathname2url' from 'urllib'`).
