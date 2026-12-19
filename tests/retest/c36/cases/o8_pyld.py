# VC-SCHEMA-BARCODES-O8 with PyLD (independent implementation)
import json, sys
from pyld import jsonld
ctx = json.load(open('cases/credentials_v2_context.json'))
def loader(url, options={}):
    if url == 'https://www.w3.org/ns/credentials/v2':
        return {'contentType': 'application/ld+json', 'contextUrl': None, 'documentUrl': url, 'document': ctx}
    raise Exception('offline: ' + url)
doc = json.load(open(sys.argv[1]))
print(jsonld.to_rdf(doc, {'format': 'application/n-quads', 'documentLoader': loader}).strip())
