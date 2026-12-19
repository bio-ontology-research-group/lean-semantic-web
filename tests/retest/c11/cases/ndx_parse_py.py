import sys, rdflib
g = rdflib.Graph()
try:
    g.parse(sys.argv[1], format='turtle'); print('rdflib', rdflib.__version__, 'parsed OK:', len(g), 'triples')
except Exception as e:
    print('rdflib', rdflib.__version__, 'ERROR:', type(e).__name__, str(e)[:300])
