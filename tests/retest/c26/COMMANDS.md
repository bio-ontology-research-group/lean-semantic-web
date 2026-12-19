# Commands (batch c26, 19 Dec 2026)
All runs: HOME=work/home, TMPDIR=work/tmp, Java -Xmx2g with -Djava.io.tmpdir=work/tmp. Inputs in cases/, raw outputs in outputs/<id>.<tool>.txt.
Tools: Jena 6.3.0, RDF4J 5.3.2, rdflib 7.6.0, pyoxigraph 0.5.14, Comunica query-sparql-rdfjs-lite 5.5.1 (reused from sparql-query/newdefects); shaclc-parse 2.0.0 (newdefects/new-query-shapes/npm); shex.js @shexjs/cli 1.0.0-alpha.33, rudof 0.3.45 (newdefects/shex); gem ld-patch 3.3.1 + rdf-turtle 3.3.1 (installed into work/gems); npm eyeleng 2.0.13, eyemind 1.0.15 (work/npm).
SHACLC (O13,O14,O15,O18): `node runners/shaclc.mjs FILE [baseIRI]` (shaclc-parse), `runners/jena.sh FILE [base]` (= `shacl parse --output=RDF [--base=..] FILE`).
SPARQL 1.2 (O3,O10,O13,O19,O20,O24): `runners/run_sparql.sh <case-dir>` (Jena, RDF4J, rdflib, Oxigraph, Comunica over cases/<dir>/*.rq + same-named .ttl).
SPARQL12-O2: `qparse --print=op --query F` (Jena), runners/Alg.java (RDF4J QueryParserUtil.parseQuery(...).getTupleExpr()), rdflib prepareQuery + pprintAlgebra.
SHAPE-SYNTAX-O10: `shex-validate -j schema.json -d data.ttl -m "<shapemap>" --human`; `rudof shex-validate -s schema.json --schema-format shexj -m shapemap_bnode.txt --shapemap-format compact data.ttl`.
LD Patch (SPARQL-RL-O14, O18): `ruby runners/ldpatch_rb.rb patch.ldp data.ttl` (GEM_HOME=work/gems). Python ldpatch 0.9 (pip, with rdflib 4.2.0) is Python 2 code: it does not run on Python 3 even with import shims; not used.
SPARQL-RL-O1: `eyeleng --data data.ttl rules.srl`, `eyemind rules.srl data.ttl` (Node 22).
Not run: SPARQL-RL-O16 (editorial numbering); Fuseki / HTTP version parameter (SPARQL12-O13) not tested.
