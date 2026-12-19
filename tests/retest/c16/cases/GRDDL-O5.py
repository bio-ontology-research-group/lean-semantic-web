import sys
from rdflib import Graph, OWL, URIRef
EX='http://example.org/'
g=Graph(); g.parse('cases/GRDDL-O5.ttl',format='turtle')
if sys.argv[1]=='owlrl':
    import owlrl; owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
else:
    import reasonable; r=reasonable.PyReasoner(); r.from_graph(g); out=r.reason(); g=Graph(); [g.add(t) for t in out]
a,b=URIRef(EX+'xsltProp'),URIRef(EX+'otherProp')
print(sys.argv[1], 'xsltProp owl:sameAs otherProp:', (a,OWL.sameAs,b) in g or (b,OWL.sameAs,a) in g)
