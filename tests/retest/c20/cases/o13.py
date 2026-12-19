import json
from pydid import DIDDocument
from pyld import jsonld
d=json.load(open("cases/CIDO13.json"))
ctx=json.load(open("cases/cid-v1-context.jsonld"))
def loader(url,options=None):
    if url=="https://www.w3.org/ns/cid/v1": return {"contentType":"application/ld+json","contextUrl":None,"documentUrl":url,"document":ctx}
    raise Exception("no "+url)
ex=jsonld.expand(d,{"documentLoader":loader})
print("pyld expand: accepted; verificationMethod properties:",", ".join(k.split('#')[-1] for k in ex[0]["https://w3id.org/security#verificationMethod"][0] if k.startswith("http")))
d2=dict(d); d2["id"]="did:example:123"; d2["verificationMethod"]=[{"id":"did:example:123#key-1","type":"Multikey","controller":"did:example:123"}]; d2["authentication"]=["did:example:123#key-1"]
try:
    doc=DIDDocument.deserialize(d2); print("pydid DIDDocument.deserialize (same document with did: ids): accepted;",type(doc.verification_method[0]).__name__)
except Exception as e: print("pydid deserialize: REJECTED",type(e).__name__,str(e)[:200].replace("\n"," "))
