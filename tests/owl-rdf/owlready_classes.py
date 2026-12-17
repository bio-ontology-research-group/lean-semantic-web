# usage: python -I owlready_classes.py file.ttl -> loads with owlready2 0.51 (via N-Triples); prints class axioms and property inverses
import sys, os, warnings, rdflib, owlready2, importlib.metadata as md
warnings.filterwarnings("ignore")
g = rdflib.Graph(); g.parse(sys.argv[1])
nt = os.path.join(os.environ["TMPDIR"], os.path.basename(sys.argv[1]) + ".nt"); g.serialize(nt, format="nt", encoding="utf-8")
w = owlready2.World(); o = w.get_ontology("file://" + nt).load(format="ntriples")
print("owlready2", md.version("owlready2"), "file", os.path.basename(sys.argv[1]))
for c in sorted(w.classes(), key=str):
    for s in c.is_a:
        if s is not owlready2.Thing: print("  ", c, "SubClassOf", s)
    for e in c.equivalent_to: print("  ", c, "EquivalentTo", e)
for p in sorted(w.object_properties(), key=str):
    print("  ", p, "inverse:", p.inverse_property)
