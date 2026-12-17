import sys, rdflib
g=rdflib.Graph(); g.parse(sys.argv[1],format='xml',publicID='http://base.example/doc')
for t in sorted(g.serialize(format='nt').splitlines()): print(t)
