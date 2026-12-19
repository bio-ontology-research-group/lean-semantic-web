# Does a PROV-O-aware OWL 2 RL reasoner understand the property used in the PROV-DC "When" mappings?
import sys
from rdflib import Graph, URIRef, Literal, RDF, XSD, Namespace
PROV=Namespace('http://www.w3.org/ns/prov#'); EX=Namespace('http://example.org/')
tool=sys.argv[1]
for prop in ['wasGeneratedAtTime','generatedAtTime']:
    g=Graph(); g.parse('cases/prov-o.ttl',format='turtle')
    defined=(PROV[prop],None,None) in g
    g.add((EX.e, PROV[prop], Literal('2020-01-01T00:00:00Z',datatype=XSD.dateTime)))
    if tool=='owlrl':
        import owlrl; owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
    else:
        import reasonable; r=reasonable.PyReasoner(); r.from_graph(g); out=r.reason(); g=Graph(); [g.add(t) for t in out]
    print(tool, 'prov:'+prop, '| term has a statement in PROV-O:', defined, '| inferred ex:e a prov:Entity:', (EX.e,RDF.type,PROV.Entity) in g)
