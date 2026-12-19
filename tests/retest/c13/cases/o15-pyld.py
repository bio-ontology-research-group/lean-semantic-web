import sys,json
from pyld import jsonld
ctx=json.load(open('<work>/full/ro-crate/src/context.jsonld'))
def loader(url,options={}):
    if url.startswith('https://w3id.org/ro/crate/1.2/context'):
        return {'contentType':'application/ld+json','contextUrl':None,'documentUrl':url,'document':ctx}
    raise Exception('unexpected fetch '+url)
jsonld.set_document_loader(loader)
doc=json.load(open(sys.argv[1]+'/ro-crate-metadata.json'))
nq=jsonld.to_rdf(doc,{'format':'application/n-quads','base':'http://example.org/crate/'})
for l in nq.splitlines(): print(l)
