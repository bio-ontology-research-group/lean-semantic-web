Inputs: obs1_lists.html/.xhtml, obs2_vocab.html, misc_cases.html (obs 5,6,9,10), obs14_ctx.ttl.
Runners: run_pyrdfa.py (pyRdfa3 3.6.5, graph_from_source, base http://example.org/base), run_rdfaparser.js
(rdfa-streaming-parser 3.1.0 via node, same base), run_rdfa.rb (rdf-rdfa 3.3.0), run_ctx.rb (Context#parse).
Outputs: out_*.txt. Blank node labels differ per run. Installs are under $DATA/semweb-audit-scratch/newdefects/rdfa/.
