import sys
from rdflib import Graph
g=Graph(); g.parse(sys.argv[1],format="turtle")
for s,p,o in g:
    if "schema" in str(s) or "schema" in str(o): print(s,p,o)
