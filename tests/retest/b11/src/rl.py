import sys, owlrl, rdflib, os
print('owlrl',owlrl.__version__ if hasattr(owlrl,'__version__') else '', 'rdflib', rdflib.__version__)
for f in sys.argv[1:]:
    g=rdflib.Graph(); g.parse(f,format='turtle')
    owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, rdfs_closure=False, axiomatic_triples=False, datatype_axioms=False).expand(g)
    inc=[(s,o) for s,p,o in g.triples((None,rdflib.URIRef('http://www.w3.org/1999/02/22-rdf-syntax-ns#type'),None)) if False]
    msgs=[str(o) for s,p,o in g.triples((None,rdflib.URIRef('http://www.w3.org/2002/07/owl#'+'inconsistent'),None))]
    err=[ (s,p,o) for s,p,o in g.triples((None,None,None)) if 'Error' in str(p) or 'error' in str(p) or 'Error' in str(o)]
    print(os.path.basename(f),'->', 'INCONSISTENT' if err else 'consistent', [str(e[2])[:100] for e in err][:2])
