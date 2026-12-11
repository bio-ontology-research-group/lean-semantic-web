Wave 4, report ext-map (ids XMAP-N). Report: audit/semweb/newdefects/ext-map.md
Installs reused (not modified): $DATA/semweb-audit-scratch/newdefects/rdb (RMLMapper, Ontop, H2, r2rml-kit, morph-kgc venv)
and $DATA/semweb-audit-scratch/newdefects/rdfa (pyRdfa venv, rdf-rdfa gems, rdfa-streaming-parser).
Scratch (databases, configs): $DATA/semweb-audit-scratch/newdefects/ext-map. Java with -Xmx1g.

R2RML O14 (XMAP-5): o14.sql, o14.ttl (o14b.ttl = without the colon triples maps, because r2rml-kit aborts on them)
  H2:  java -cp h2-2.2.224.jar org.h2.tools.RunScript -url jdbc:h2:$S/h2o14 -user sa -script o14.sql
  RMLMapper: java -cp rmlmapper-8.1.0-r380-all.jar:h2-2.2.224.jar be.ugent.rml.cli.Main -m o14.ttl -dsn jdbc:h2:$S/h2o14 -u sa -p "" -b <BASE> -s nquads
       BASE = http://example.com/base/ (out_*_slashbase) or http://example.com/a/../ (out_*_dotbase)
  Ontop 5.5.0: ontop materialize -m o14.ttl -p ontop.properties -f ntriples -o out_ontop_o14.nt  (no base option; built-in base)
  morph-kgc 2.10.0: python -m morph_kgc morph_o14.ini (SQLite copy of o14.sql; no base option)
  r2rml-kit: dump_rdf -b <BASE> -l o14.sql o14.ttl / o14b.ttl
Direct Mapping obs 17/18 (XMAP-2, XMAP-3): dm.sql
  r2rml-kit: dump_rdf --w3c -b <BASE> -l dm.sql   BASE = http://foo.example/DB/ (DBslash) or http://foo.example/DB (DBnoslash)
  Ontop: ontop bootstrap -b <BASE> -p ontopdm.properties -m boot_X.obda -t boot_X.owl ; ontop materialize -m boot_X.obda -t boot_X.owl ...
RDFa (XMAP-8..): rdfa*.html, base http://example.org/base, host HTML5
  python -I run_pyrdfa.py rdfa*.html > out_pyrdfa.txt
  GEM_PATH=<gems>:/usr/lib/ruby/gems/3.3.0:... ruby run_rdfa.rb FILE html5 >> out_ruby.txt
  node run_rdfaparser.js FILE text/html >> out_rdfastreaming.txt   (run from the node install dir)
  XSD (obs 29, 30): python -I run_xsd30.py rdfa30_term.xsd > out_xsd_rdfa30.txt (lxml/libxml2 and xmlschema;
  xhtml-datatypes-1.xsd.live fetched from https://www.w3.org/MarkUp/SCHEMA/xhtml-datatypes-1.xsd on 11 Dec 2026)
  rdfa-ns-live.ttl: https://www.w3.org/ns/rdfa.ttl fetched 11 Dec 2026 (obs 35).
Blank node labels differ per run.
