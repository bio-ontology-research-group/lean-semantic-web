import json
from pydid import DIDDocument
from pyld import jsonld
from rdflib import Graph
ctx=json.load(open("cases/cid-v1-context.jsonld"))
def loader(url,options=None):
    if url=="https://www.w3.org/ns/cid/v1": return {"contentType":"application/ld+json","contextUrl":None,"documentUrl":url,"document":ctx}
    raise Exception("no "+url)
d=json.load(open("cases/CID-example12.json"))
ex=jsonld.expand(d,{"documentLoader":loader})
a=ex[0]["https://w3id.org/security#authenticationMethod"]
print("pyld expand: accepted; authentication entries:",len(a),"->"," | ".join(x["@id"]+(" (embedded node)" if len(x)>1 else " (reference only)") for x in a))
doc=DIDDocument.deserialize(json.load(open("cases/CID-example12-did.json")))
print("pydid (same shape with did: ids): accepted;",[type(x).__name__+":"+str(getattr(x,'id',x)) for x in doc.authentication])
