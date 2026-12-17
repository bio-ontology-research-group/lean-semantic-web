import sys, rdflib
print("rdflib", rdflib.__version__)
g=rdflib.Graph()
for r in g.query(open(sys.argv[1]).read()): print({str(k):str(v) for k,v in r.asdict().items()})
