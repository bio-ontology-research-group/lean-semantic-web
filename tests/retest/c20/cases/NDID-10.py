import json
from pydid import DID, DIDUrl, DIDDocument
for s in ["did:example:123","did:example:123#keys-1","#key-1"]:
    print(repr(s),"DID.is_valid:",DID.is_valid(s),"| DIDUrl.is_valid:",DIDUrl.is_valid(s))
def doc(auth):
    return {"@context":"https://www.w3.org/ns/did/v1","id":"did:example:123",
      "verificationMethod":[{"id":"did:example:123#keys-1","type":"Multikey","controller":"did:example:123","publicKeyMultibase":"z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"}],
      "authentication":auth}
for a in (["did:example:123#keys-1"],["did:example:123"],["#keys-1"]):
    try:
        d=DIDDocument.deserialize(doc(a)); print("authentication",a,"-> accepted, parsed as",[type(x).__name__+":"+str(x) for x in d.authentication])
    except Exception as e: print("authentication",a,"-> REJECTED:",type(e).__name__,str(e)[:150])
