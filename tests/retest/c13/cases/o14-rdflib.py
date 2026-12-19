import sys,json
from rdflib import Graph, URIRef, Literal
from rdflib.plugins.shared.jsonld import util
from rdflib.plugins.shared.jsonld import context as jc
ctx=json.load(open('<work>/full/ro-crate/src/context.jsonld'))
orig=util.source_to_json
def patched(source,*a,**k):
    if isinstance(source,str) and source.startswith('https://w3id.org/ro/crate/1.2/context'): return ctx,None
    return orig(source,*a,**k)
util.source_to_json=patched; jc.source_to_json=patched
for f in sys.argv[1:]:
    g=Graph(); g.parse(f+'/ro-crate-metadata.json',format='json-ld',publicID='http://example.org/crate/')
    print('###',f)
    for s,p,o in g.triples((None,URIRef('http://schema.org/mentions'),None)):
        print('  mentions object:',type(o).__name__,repr(str(o)))
