import json,pydid
from pydid import DIDUrl, DIDDocument
for u in ["did:example:123?hl=zQmWvQxTqbG2Z9HPJgG57jjwR154cKhbtJenbyYTWkjgF3e","did:example:123?hl=h\u00e9llo","did:example:123?hl=a%20b","did:example:123?hl=\u2603"]:
    try: x=DIDUrl.parse(u); print(repr(u),"-> parsed, query =",x.query)
    except Exception as e: print(repr(u),"-> REJECTED:",str(e)[:100])
doc=lambda k:{"@context":["https://www.w3.org/ns/did/v1","https://w3id.org/security/suites/ed25519-2020/v1"],"id":"did:example:123","verificationMethod":[{"id":"did:example:123#k","type":"Ed25519VerificationKey2020","controller":"did:example:123","publicKeyMultibase":k}]}
for k in ["z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK","not multibase at all!!","z0OIl","","\u00e9\u00e9"]:
    try: d=DIDDocument.deserialize(doc(k)); print("publicKeyMultibase",repr(k),"-> ACCEPTED by pydid")
    except Exception as e: print("publicKeyMultibase",repr(k),"-> REJECTED:",str(e).replace("\n"," | ")[:120])
