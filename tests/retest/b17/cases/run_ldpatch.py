import sys
sys.path.insert(0, 'tools/ldpatch-src/ldpatch-0.9')
import ldpatch
from rdflib import Graph, URIRef
from rdflib.collection import Collection
data, patch = sys.argv[1], sys.argv[2]
g = Graph(); g.parse(data, format='turtle')
try:
    with open(patch) as f:
        ldpatch.apply(f, g, 'http://example.org/base')
    head = g.value(URIRef('http://example.org/s'), URIRef('http://example.org/p'))
    print("RESULT: patch applied, no error; list now:", [str(x) for x in Collection(g, head)])
except Exception as e:
    print("RESULT: error", type(e).__name__, str(e)[:200])
