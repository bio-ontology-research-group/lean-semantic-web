# Commands (batch c17)
Work dir: . (HOME=work/home, TMPDIR=work/tmp). Inputs in cases/, outputs in outputs/, wrappers in bin/.
Tools (reused read-only from <work>/newdefects/):
- pyRdfa3 3.6.5 (venv rdfa/venv, rdflib 7.6.0): bin/pyrdfa.sh <file>
- rdfa-streaming-parser 3.1.0 (node 20): bin/js.sh <file> <contentType>
- rdf-rdfa 3.3.0 (ruby gems; nokogiri HTML5 reader, racc stub gemspec in gems/): bin/rb.sh <file> html5|xhtml1
- bin/run3.sh ID file [contentType] [rubyHostLanguage] runs the three RDFa readers (HTML-RDFA-O8, O9, O11, O21, O23)
- Microdata: microdata-rdf-streaming-parser 3.1.0 (bin/mdjs.sh) and rdf-microdata 3.3.0 (bin/mdrb.sh; gem installed into work gems/); bin/runmd.sh ID file.
  MDREG=<registry.json> selects a registry for both (default for the gem: cases/registry-default.json, a copy of the gem's local etc/registry.json; no network).
  HTML-RDFA-O15/16/18/19 default registries; O20 with MDREG=cases/registry-O20.json; O25 with MDREG=cases/registry-O25-{example1,toplevel}.json
- HTML-RDFA-O25 Example 17 Turtle: rdflib 7.6.0 (bin/ttl_rdflib.py), n3.js 2.13.12 (bin/ttl_n3.js), rdf-turtle 3.3.1 (bin/ttl_rb.rb)
- OWL-RL-RIF-O22: SPARQL parse of the two CONSTRUCT queries copied from PROV-DC (cases/OWL-RL-RIF-O22.*.rq; .dotfixed = stray "." before "]" removed; .bothfixed = also ";" added):
  rdflib 7.6.0 prepareQuery (bin/rq_rdflib.py), pyoxigraph 0.5.14 (bin/rq_ox.py), Apache Jena 3.13.1 qparse --query
- outputs/editorial-checks.txt: python3 text extraction from the saved specification copies (checks that the quoted passages are in the saved text; not an implementation).
No RIF engine/parser exists on PyPI, npm (searched: rif, pyRIF [rotamer interaction fields, unrelated], rif-bld, rif-parser, ...) so the RIF-presentation-syntax entries are untestable.
