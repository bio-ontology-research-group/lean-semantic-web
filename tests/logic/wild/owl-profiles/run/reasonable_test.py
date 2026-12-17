import reasonable, rdflib
from rdflib import RDF, URIRef
print("reasonable", __import__('importlib.metadata').metadata.version('reasonable'))
r=reasonable.PyReasoner()
g=rdflib.Graph(); g.parse("run/prof2.ttl")
r.from_graph(g)
out=r.reason()
D=URIRef("http://example.org/prof2#D"); a=URIRef("http://example.org/prof2#a")
trip=[(str(s),str(p),str(o)) for s,p,o in out]
print("n",len(trip)); print(":a a :D ?", (str(a),str(RDF.type),str(D)) in trip)
print([t for t in trip if 'sameAs' in t[1]][:6])
g=rdflib.Graph(); g.parse("run/prof1.ttl"); r=reasonable.PyReasoner(); r.from_graph(g)
try:
    out=r.reason(); print("prof1: no error, n=",len(list(out)))
except Exception as e: print("prof1 exception:",repr(e)[:300])
