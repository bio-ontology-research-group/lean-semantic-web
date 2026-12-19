import sys
from rdflib import Graph, RDF, URIRef
import owlrl, importlib.metadata as m
g=Graph(); g.parse(sys.argv[1], format='turtle')
n0=len(g)
owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, rdfs_closure=True).expand(g)
print('owlrl', m.version('owlrl'), 'rdflib', m.version('rdflib'), 'triples before/after', n0, len(g))
for s in ['http://example.org/data#assignment1','http://example.org/data#descSet','http://example.org/data#TreeB']:
    ts=sorted(str(o) for o in g.objects(URIRef(s),RDF.type) if str(o).startswith('https://w3id.org/shapetrees'))
    print(s.split('#')[1],'inferred types:',ts)
