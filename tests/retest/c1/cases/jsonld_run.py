import sys,json
from pyld import jsonld
AS='https://www.w3.org/ns/activitystreams'
ctx=json.load(open(sys.argv[1]))
def loader(url,options={}):
    if url==AS: return {'contentType':'application/ld+json','contextUrl':None,'documentUrl':url,'document':ctx}
    raise Exception('no '+url)
jsonld.set_document_loader(loader)
for f in sys.argv[2:]:
    doc=json.load(open(f))
    nq=jsonld.to_rdf(doc,{'format':'application/n-quads'})
    ex=jsonld.expand(doc); print('## '+f.split('/')[-1]); print('N-Quads:'); print(nq.strip() or '(no triples)'); print('expanded: '+json.dumps(ex))
