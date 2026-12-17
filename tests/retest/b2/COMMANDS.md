# Commands (batch b2)

Work dir: $DATA/semweb-audit-scratch/retest/b2 (TMPDIR=work/tmp). Inputs in cases/, outputs in outputs/.
Tools (installs from earlier tests under $DATA/semweb-audit-scratch/newdefects/):
- pyRdfa3 3.6.5 (python venv rdfa/venv, rdflib 7.6.0)         -> bin/pyrdfa.sh <file>      (graph_from_source, base http://example.org/base)
- rdfa-streaming-parser 3.1.0 (node 20, rdfa/node)            -> bin/js.sh <file> <contentType>
- rdf-rdfa 3.3.0 (ruby gems, rdf 3.3.4, rdf-turtle 3.3.1)     -> bin/rb.sh <file> [hostLanguage]  (statements printed without validation)
- bin/run3.sh ID file [contentType] [rubyHostLanguage] runs the three RDFa readers and writes outputs/ID.<tool>.txt
RDFa entries: NRDFA-3, 4, 8, 12, 16, 17 (ex51, ex129, ex123), 18, 21, 22, 24 : bin/run3.sh NRDFA-<n> cases/NRDFA-<n>.html
 (NRDFA-19 and 23 are XML+RDFa: bin/run3.sh NRDFA-19 cases/NRDFA-19.xml application/xml xml)
NRDFA-11: bin/pyrdfa_pg.sh (processor graph on), bin/rb_pg.sh (processor graph via rdfagraph option), bin/js.sh (no processor graph)
NRDFA-13: ruby bin/ctx.rb cases/NRDFA-13.ttl  (RDF::RDFa::Context#parse on a context graph)
NRDFA-15 / 17-ex121: Turtle parsers on the examples copied from the specification:
  rdflib 7.6.0 (bin/rdflib_ttl.py), Jena riot 3.13.1 --validate, n3.js 2.13.12 (N3.Parser), rdf-turtle 3.3.1 (RDF::Graph.load validate)
NRDFA-20: local python http.server on 127.0.0.1 (random port, started and stopped by me) serving srv/v (RDFa vocabulary);
  ruby bin/rdfa_exp.rb cases/NRDFA-20.html (vocab_expansion false/true); python bin/pyrdfa_exp.py <pkgdir> cases/NRDFA-20.html
  pyRdfa3 3.6.5 crashes with ImportError on vocab_expansion (outputs/NRDFA-20.pyrdfa3-unpatched-crash.txt); a copy of the package
  with one import line fixed is in patched/ (outputs/NRDFA-20.pyrdfa3-patched.txt)
NRDFA-7: node bin/orphan.js <rdfa-core.html> (htmlparser2 10.1.0) and python3.12 html.parser: visible "-->" count in the saved specification
NRDB-O13: cases/NRDB-O13.{sql,ttl}; SQLite for morph-kgc 2.10.0 (python -m morph_kgc rdb/morph.ini); H2 2.2.224 for Ontop 5.5.0
  (ontop materialize -m ... -p rdb/ontop.properties -f turtle) and RMLMapper 8.1.0 (java -Xmx2g -jar ... -m ... -dsn jdbc:h2:... -s nquads);
  r2rml-kit 0.1-SNAPSHOT (dump_rdf -l cases/NRDB-O13.sql cases/NRDB-O13.ttl)
Untestable / not run: NRDFA-16 schema part (the undefined item type is only checkable by reading the schema)
