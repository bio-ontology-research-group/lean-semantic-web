import sys, rdflib, owlrl, logging
logging.disable(logging.CRITICAL)
g=rdflib.Graph(); g.parse(sys.argv[1]); n0=set(g)
cl=owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, rdfs_closure=False, axiomatic_triples=False, datatype_axioms=False)
cl.expand(g)
print("input", sys.argv[1], "owlrl", owlrl.__version__)
for t in sorted(set(g)-n0, key=str):
    if 'rror' in str(t) or 'nconsist' in str(t) or ('integer' in str(t) or 'dateTime' in str(t)) and 'type' in str(t): print("  new:", tuple(str(x) for x in t)[:3])
print("  error attrs:", [ (k, getattr(cl,k)) for k in dir(cl) if 'err' in k.lower()][:3])
