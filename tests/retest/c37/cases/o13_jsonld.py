import sys, json, subprocess
from rdflib import Graph
ctx=json.loads(open(sys.argv[1]).read())
doc={"@context":ctx["@context"],"@id":"http://example.org/p1","@type":"Person","name":"Alex"}
g=Graph(); g.parse(data=json.dumps(doc),format="json-ld")
for t in sorted(g): print(*t)
