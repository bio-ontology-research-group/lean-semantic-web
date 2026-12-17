import sys, rdflib, pyoxigraph as ox
data, qf = sys.argv[1], sys.argv[2]; q = open(qf).read()
g = rdflib.Graph(); g.parse(data, format="turtle"); print("rdflib", rdflib.__version__, "ASK", g.query(q).askAnswer)
s = ox.Store(); s.load(open(data,'rb').read(), format=ox.RdfFormat.TURTLE, base_iri="http://example.org/"); print("pyoxigraph 0.5.14 ASK", s.query(q))
