import json
from pydid import DIDDocument
cases=json.load(open("cases/o26_cases.json"))
for n,vm in cases.items():
    d={"@context":"https://www.w3.org/ns/did/v1","id":"did:example:123","verificationMethod":[vm]}
    try:
        doc=DIDDocument.deserialize(d); print("pydid",n,"-> accepted as",type(doc.verification_method[0]).__name__)
    except Exception as e: print("pydid",n,"-> REJECTED:",str(e).replace("\n"," ")[:200])
