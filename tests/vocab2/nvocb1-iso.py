import rdflib,sys
from rdflib import RDFS, OWL, BNode, URIRef
g=rdflib.Graph(); g.parse(sys.argv[1],format='turtle'); mode=sys.argv[3]
if mode=='nomember':
    for s,p,o in list(g.triples((None,None,RDFS.member))): g.remove((s,p,o))
    for b in list(g.subjects(OWL.inverseOf,RDFS.member)):
        for t in list(g.triples((None,None,b))): g.remove(t)
        for t in list(g.triples((b,None,None))): g.remove(t)
if mode=='nochain':
    for s,o in list(g.subject_objects(OWL.propertyChainAxiom)):
        if str(s)=='http://www.w3.org/ns/sosa/hasFeatureOfInterest': g.remove((s,OWL.propertyChainAxiom,o))
g.serialize(sys.argv[2],format='turtle')
