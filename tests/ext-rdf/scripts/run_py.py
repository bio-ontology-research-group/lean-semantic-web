# rdflib + owlrl (RDFS_Semantics, and OWLRL_Semantics) closure, then the SPARQL query; pyoxigraph plain query.
import sys, importlib.metadata as md
import rdflib, owlrl
data, query = sys.argv[1], open(sys.argv[2]).read()
print("rdflib", rdflib.__version__, "owlrl", md.version("owlrl"))
def show(g, label):
    print("==", label)
    r = g.query(query)
    if r.type == "ASK": print("ASK", r.askAnswer)
    else:
        for row in r: print(row.row, "|", row.present)
g = rdflib.Graph().parse(data, format="turtle"); show(g, "rdflib, no reasoner")
for name, sem in [("owlrl RDFS_Semantics", owlrl.RDFS_Semantics), ("owlrl OWLRL_Semantics", owlrl.OWLRL_Semantics)]:
    g = rdflib.Graph().parse(data, format="turtle")
    owlrl.DeductiveClosure(sem, axiomatic_triples=True, datatype_axioms=True).expand(g)
    show(g, name + " (axiomatic_triples=True)")
try:
    import pyoxigraph as ox
    s = ox.Store(); s.load(path=data, format=ox.RdfFormat.TURTLE)
    print("== pyoxigraph", md.version("pyoxigraph"), "no reasoner")
    r = s.query(query)
    if not hasattr(r, "variables"): print("ASK", bool(r))
    else:
        for row in r: print(row["row"], "|", row["present"])
except ImportError as e: print("pyoxigraph not available", e)
