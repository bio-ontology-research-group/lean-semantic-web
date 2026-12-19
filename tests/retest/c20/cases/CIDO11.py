import json,sys
from pydid import DIDDocument
for f in ("CIDO11.json","CIDO11b.json"):
    d=json.load(open("cases/"+f)); doc=DIDDocument.deserialize(d)
    print("==",f,"authentication=",d["authentication"],"VM id=",d["verificationMethod"][0]["id"])
    for ref in ("#key-1","did:example:123#key-1"):
        try: r=doc.dereference(ref); print("pydid dereference",repr(ref),"->",type(r).__name__,getattr(r,'id',r))
        except Exception as e: print("pydid dereference",repr(ref),"-> error",type(e).__name__,str(e)[:100])
