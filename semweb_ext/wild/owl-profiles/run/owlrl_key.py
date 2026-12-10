import rdflib, owlrl
from rdflib import URIRef, RDF
for f,b in (("run/prof2.ttl","anonymous"),("run/prof2-named.ttl","named")):
    g=rdflib.Graph(); g.parse(f); owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
    print(b,":a a :D ?",(URIRef("http://example.org/prof2#a"),RDF.type,URIRef("http://example.org/prof2#D")) in g)
