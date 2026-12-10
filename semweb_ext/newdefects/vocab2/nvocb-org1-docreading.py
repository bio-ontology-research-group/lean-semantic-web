import rdflib,sys
from rdflib import RDFS, URIRef
O='http://www.w3.org/ns/org#'
g=rdflib.Graph(); g.parse(sys.argv[1],format='turtle')
for p,kind in (('hasUnit',RDFS.domain),('unitOf',RDFS.range),('hasRegisteredSite',RDFS.domain)):
    g.remove((URIRef(O+p),kind,URIRef(O+'FormalOrganization'))); g.add((URIRef(O+p),kind,URIRef(O+'Organization')))
g.serialize(sys.argv[2],format='turtle')
