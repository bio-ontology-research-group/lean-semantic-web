# usage: python -I horned_probe.py file.(owl|rdf|ttl)  -> parses with py-horned-owl, prints every component
# (.ttl files are converted to RDF/XML with rdflib first, since py-horned-owl reads RDF/XML)
import sys, os, rdflib, pyhornedowl, importlib.metadata as md
p = sys.argv[1]
if p.endswith(".ttl"):
    g = rdflib.Graph(); g.parse(p)
    out = os.path.join(os.environ.get("TMPDIR", "."), os.path.basename(p) + ".owl")
    g.serialize(out, format="xml"); p = out
print("py-horned-owl", md.version("py-horned-owl"), "file", os.path.basename(sys.argv[1]))
o = pyhornedowl.open_ontology_from_file(p, "owl")
for c in sorted(type(x.component).__name__ + " " + str(x) for x in o.get_axioms()):
    print("  ", c)
