import sys, pyshacl, rdflib
g = rdflib.Graph().parse(sys.argv[1])
pyshacl.validate(g, shacl_graph=g, advanced=True, inplace=True)
for s,p,o in sorted(g.triples((rdflib.URIRef("http://example.org/n"), None, None))):
    if "out" in str(p): print(p.split('/')[-1], o.n3())
print("pyshacl", pyshacl.__version__, "rdflib", rdflib.__version__)
