import sys,rdflib
g=rdflib.Graph()
try:
    g.parse(sys.argv[1],format='turtle',publicID='https://bob.example.org/acl'); print('rdflib',rdflib.__version__,'parsed',len(g),'triples')
    for t in g: print(*t)
except Exception as e: print('rdflib',rdflib.__version__,'ERROR:',type(e).__name__,str(e)[:300])
