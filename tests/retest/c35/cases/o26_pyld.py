import json,sys
from pyld import jsonld
from importlib.metadata import version
ctx=json.load(open('node/node_modules/@digitalbazaar/credentials-context/contexts/v2.jsonld'))
def loader(url,options={}):
    if url=='https://www.w3.org/ns/credentials/v2': return {'contentType':'application/ld+json','contextUrl':None,'documentUrl':url,'document':ctx}
    raise Exception('no local copy of '+url)
jsonld.set_document_loader(loader)
print('PyLD',version('pyld'))
for f in ['bsl_ex4_validFrom','bsl_ex6_issuanceDate']:
    d=json.load(open('cases/%s.json'%f))
    out=jsonld.expand(d)
    print(f,'PyLD expand: date-like keys:',[k for k in out[0] if 'valid' in k.lower() or 'issuance' in k.lower()])
