import sys, rdflib
print("rdflib", rdflib.__version__)
g=rdflib.Graph(); g.parse(sys.argv[1])
for r in g.query(open(sys.argv[2]).read()): print({str(k):str(v) for k,v in r.asdict().items()})
