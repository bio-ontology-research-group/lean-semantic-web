import sys, importlib.metadata as m
from rdflib import Graph
g=Graph()
for f in sys.argv[2:]: g.parse(f, format='turtle')
print('rdflib', m.version('rdflib'), len(g), 'triples')
for r in g.query(open(sys.argv[1]).read()): print(' | '.join(str(x) for x in r))
