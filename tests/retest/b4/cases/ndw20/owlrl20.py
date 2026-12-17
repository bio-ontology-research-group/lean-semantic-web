import sys, rdflib, owlrl
print("owlrl", owlrl.__version__ if hasattr(owlrl,"__version__") else "7.6.2", "rdflib", rdflib.__version__)
for f in sys.argv[1:]:
    g = rdflib.Graph(); g.parse(f); before = set(g)
    dc = owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, rdfs_closure=True, datatype_axioms=True)
    dc.expand(g)
    new = [t for t in g if t not in before]
    errs = [t for t in new if str(t[1]).endswith("agent-ont#error")]
    print("==", f, "| triples added:", len(new), "| datatype error messages:", len(errs))
    for t in errs: print("   ", t)
