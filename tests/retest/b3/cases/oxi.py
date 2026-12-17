import sys, pyoxigraph
print("pyoxigraph", pyoxigraph.__version__)
s=pyoxigraph.Store()
res=s.query(open(sys.argv[1]).read()); vs=res.variables
for sol in res: print({str(v):sol[v].value for v in vs})
