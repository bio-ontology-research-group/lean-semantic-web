import sys, owlrl
from rdflib import Graph, URIRef
g=Graph().parse(sys.argv[1]); owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
P=URIRef('http://www.w3.org/ns/prov#specializationOf')
print('owlrl', owlrl.__version__, 'prov:specializationOf triples about example.org:', sorted((str(s),str(o)) for s,o in g.subject_objects(P) if 'example.org' in str(s)))
