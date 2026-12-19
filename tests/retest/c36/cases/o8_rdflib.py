# VC-SCHEMA-BARCODES-O8 with rdflib's JSON-LD parser. The context URL is replaced by the saved content of the v2 context (offline).
import json, sys
from rdflib import Graph
ctx = json.load(open('cases/credentials_v2_context.json'))
doc = json.load(open(sys.argv[1]))
doc['@context'] = [ctx if c == 'https://www.w3.org/ns/credentials/v2' else c for c in doc['@context']]
g = Graph()
g.parse(data=json.dumps(doc), format='json-ld')
print(g.serialize(format='nt').strip() or '(no triples)')
