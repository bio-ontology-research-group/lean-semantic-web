import sys,json
from rdflib import Graph
from rdflib.plugins.shared.jsonld import util
from rdflib.plugins.shared.jsonld import context as jc
ctx=json.load(open('<work>/full/ro-crate/src/context.jsonld'))
orig=util.source_to_json
def patched(source,*a,**k):
    if isinstance(source,str) and source.startswith('https://w3id.org/ro/crate/1.2/context'): return ctx,None
    return orig(source,*a,**k)
util.source_to_json=patched; jc.source_to_json=patched
g=Graph(); g.parse(sys.argv[1]+'/ro-crate-metadata.json',format='json-ld',publicID='http://example.org/crate/')
for l in sorted(g.serialize(format='nt').splitlines()): print(l)
