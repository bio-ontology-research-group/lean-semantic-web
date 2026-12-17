# usage: python -I horned_write.py in.ofn -> parses functional syntax with py-horned-owl, prints RDF/XML re-read as N-Triples (sorted)
import sys, os, rdflib, pyhornedowl
o = pyhornedowl.open_ontology_from_file(sys.argv[1], "ofn")
out = os.path.join(os.environ["TMPDIR"], os.path.basename(sys.argv[1]) + ".horned.owl")
o.save_to_file(out, "owl")
g = rdflib.Graph(); g.parse(out, format="xml")
for t in sorted(l for l in g.serialize(format="nt").splitlines() if l.strip()): print(t)
