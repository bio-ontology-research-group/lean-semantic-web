import sys, pyoxigraph
s=pyoxigraph.Store(); s.load(path=sys.argv[1], format=pyoxigraph.RdfFormat.TURTLE)
res=s.query(open(sys.argv[2]).read()); vs=res.variables
print("pyoxigraph", pyoxigraph.__version__)
for sol in res: print({str(v):str(sol[v]) for v in vs})
