import sys, rdflib, owlrl
g=rdflib.Graph(); g.parse(sys.argv[1],format='turtle')
owlrl.DeductiveClosure(owlrl.RDFS_Semantics, axiomatic_triples=True, datatype_axioms=False).expand(g)
for s,p,o in sorted(g):
    t=' '.join(x.n3() for x in (s,p,o))
    if 'example.org' in t: print(t)
