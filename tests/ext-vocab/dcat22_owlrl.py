import sys, owlrl, rdflib
from rdflib import Graph, RDF, URIRef
g=Graph().parse(sys.argv[1])
n0=len(g)
owlrl.DeductiveClosure(owlrl.RDFS_OWLRL_Semantics, axiomatic_triples=False).expand(g)
err=list(g.subjects(RDF.type, URIRef('http://www.w3.org/2002/07/owl#Nothing')))
incon=[ (s,p,o) for s,p,o in g if str(p).endswith('#error') or 'Error' in str(o)]
print(f"owlrl {owlrl.__version__} RDFS+OWL-RL closure: {n0} -> {len(g)} triples; owl:Nothing members: {len(err)}; error-like triples: {len(incon)}")
for t in incon[:5]: print('  ',t)
